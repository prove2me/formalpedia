-- Prove2me | solution 1 for PathORAMCap.proposition_4_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:43.459052+00:00
-- url     : https://prove2.me/submissions/d131310a-534a-4355-b3f8-e2b09075edae

import Definitions.hex_9e.hex_c4.Def_PathORAMCap_QLaw


set_option autoImplicit false
set_option linter.deprecated false
open scoped ENNReal BigOperators
namespace PathORAMCap
namespace MomentAtoms

private def val (a : Array ℕ) (i : ℕ) := a[i]?.getD 0
private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n
private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) :
    accum f n = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [accum,Finset.sum_range_succ, *]

private abbrev D : ℕ := 1099511627776
private noncomputable def weight (k : ℕ) := ENNReal.ofReal ((k:ℝ)/D)
private def Lower (a : Array ℕ) (p : PMF ℕ) := ∀ i, weight (val a i) ≤ p i

private def allChecks (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
private theorem checked {n : ℕ} {f : ℕ → Bool} (h : allChecks n f=true) {k : ℕ} (hk : k<n) :
    f k=true := by simpa [allChecks,List.all_eq_true] using (show f k = true from
      List.all_eq_true.mp h k (List.mem_range.mpr hk))

private theorem lower_of_entries {a : Array ℕ} {p : PMF ℕ}
    (h : ∀ k<a.size, weight (val a k) ≤ p k) : Lower a p := by
  intro k; by_cases hk : k<a.size
  · exact h k hk
  · simp [val,Array.getElem?_eq_none (by omega : a.size ≤ k),weight]

private noncomputable def addLaw (p q : PMF ℕ) :=
  p.bind fun a => q.bind fun b => PMF.pure (a+b)

private theorem addLaw_lower (p q : PMF ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p i*q (k-i) ≤ addLaw p q k := by
  unfold addLaw
  rw [PMF.bind_apply]
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (k+1)))
  apply Finset.sum_le_sum; intro i hi
  have h : i ≤ k := by simpa using hi
  apply mul_le_mul_of_nonneg_left _ (zero_le); rw [PMF.bind_apply]
  apply le_trans _ (ENNReal.le_tsum (k-i))
  simp [PMF.pure_apply,show i+(k-i)=k by omega]

private def convOK (a b c : Array ℕ) := allChecks c.size fun k =>
  decide (val c k * D ≤ accum (fun i => val a i * val b (k-i)) (k+1))

private theorem conv_lower (a b c : Array ℕ) (p q : PMF ℕ) (ha : Lower a p) (hb : Lower b q)
    (hc : convOK a b c=true) : Lower c (addLaw p q) := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  rw [accum_eq] at h
  apply le_trans _ (addLaw_lower p q k)
  calc
    weight (val c k) ≤ ∑ i ∈ Finset.range (k+1), weight (val a i)*weight (val b (k-i)) := by
      have prod (i : ℕ) : weight (val a i)*weight (val b (k-i)) =
          ENNReal.ofReal (((val a i:ℝ)/D)*((val b (k-i):ℝ)/D)) := by
        unfold weight; rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (val a i:ℝ)/D)]
      simp_rw [prod]
      unfold weight
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have eq (i : ℕ) : ((val a i:ℝ)/D)*((val b (k-i):ℝ)/D) =
          ((val a i:ℝ)*(val b (k-i):ℝ))/(D*D) := by ring
      simp_rw [eq]; rw [← Finset.sum_div]
      have bound : (val c k : ℝ)*D ≤ ∑ i ∈ Finset.range (k+1), (val a i:ℝ)*(val b (k-i):ℝ) := by exact_mod_cast h
      norm_num at bound ⊢; linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hb _) (zero_le) (zero_le)

private theorem next_law (Z h : ℕ) : QLaw Z (h+1) =
    (addLaw geomHalf (addLaw (QLaw Z h) (QLaw Z h))).map (fun n => n-Z) := by
  simp [QLaw,addLaw,PMF.map_bind,PMF.bind_bind,Nat.add_assoc,PMF.pure_map]

private def cutOK (a b : Array ℕ) (Z : ℕ) := allChecks b.size fun k =>
  decide (val b k ≤ if k=0 then accum (val a) (Z+1) else val a (k+Z))

private theorem cut_lower (a b : Array ℕ) (p : PMF ℕ) (Z : ℕ) (ha : Lower a p)
    (hc : cutOK a b Z=true) : Lower b (p.map (fun i => i-Z)) := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  change weight (val b k) ≤ (p.bind fun i => PMF.pure (i-Z)) k
  rw [PMF.bind_apply]
  cases k with
  | zero =>
    simp only [if_pos rfl,accum_eq] at h
    apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (Z+1)))
    calc
      weight (val b 0) ≤ ∑ i ∈ Finset.range (Z+1), weight (val a i) := by
        simp_rw [weight]; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_div]
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast h
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro i hi
        have hh : i-Z=0 := by simp at hi; omega
        simpa [PMF.pure_apply,hh] using ha i
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false] at h
    apply le_trans _ (ENNReal.le_tsum (k+1+Z))
    simp only [Nat.add_sub_cancel,PMF.pure_apply_self,mul_one]
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))).trans (ha _)


private def geomOK (a : Array ℕ) := allChecks a.size fun k => decide (val a k*2^(k+1)≤D)

private theorem geom_lower (a : Array ℕ) (hc : geomOK a=true) : Lower a geomHalf := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ k)
  apply ENNReal.ofReal_le_ofReal
  have hr : (val a k:ℝ)*2^(k+1) ≤ D := by exact_mod_cast h
  have e : ProbabilityTheory.geometricPMFReal (1/2) k = 1/(2:ℝ)^(k+1) := by
    simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]
  rw [e,div_le_div_iff₀ (by norm_num : (0:ℝ)<D) (by positivity)]
  simpa using hr


private theorem atom_upper (a : Array ℕ) (p : PMF ℕ) (ok : Lower a p) (k u : ℕ)
    (hk : k < a.size)
    (cert : D ≤ u + accum (fun j => if j=k then 0 else val a j) a.size) :
    p k ≤ weight u := by
  let s := Finset.range a.size
  have hmem : k ∈ s := Finset.mem_range.mpr hk
  have cap : ∑ j ∈ s, (p j).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun j _ => p.apply_ne_top j)]
    have ht := ENNReal.sum_le_tsum (f:=fun j => p j) s
    rw [p.tsum_coe] at ht
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) ht
  have lower (j) : (val a j:ℝ)/D ≤ (p j).toReal := by
    have t := ENNReal.toReal_mono (p.apply_ne_top j) (ok j)
    change (ENNReal.ofReal ((val a j:ℝ)/D)).toReal ≤ _ at t
    rwa [ENNReal.toReal_ofReal (by positivity)] at t
  have bound : ∑ j ∈ s, (if j=k then (p k).toReal else (val a j:ℝ)/D) ≤ 1 := by
    apply le_trans _ cap
    apply Finset.sum_le_sum; intro j _
    split <;> simp_all
  have eq (j) : (if j=k then (p k).toReal else (val a j:ℝ)/D) =
      (if j=k then (p k).toReal else 0) + ((if j=k then 0 else val a j : ℕ):ℝ)/D := by
    split <;> simp_all
  simp_rw [eq] at bound
  rw [Finset.sum_add_distrib,← Finset.sum_div] at bound
  simp only [Finset.sum_ite_eq',hmem,if_true] at bound
  rw [accum_eq] at cert
  have realcert : (D:ℝ) ≤ u + ∑ j ∈ s, ((if j=k then 0 else val a j : ℕ):ℝ) := by
    exact_mod_cast cert
  apply (ENNReal.toReal_le_toReal (p.apply_ne_top k) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num only [D,Nat.cast_ofNat] at bound realcert ⊢
  linarith only [bound,realcert]

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def geom : Array ℕ := #[
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296,
  2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216,
  8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536,
  32768, 16384, 8192, 4096, 2048, 1024, 512, 256,
  128, 64, 32, 16, 8, 4, 2, 1
]

private theorem geomCheck : geomOK geom=true := by decide +kernel

private def p0 : Array ℕ := #[
  1099511627776
]

private theorem p0_ok : Lower p0 (QLaw 4 0) := by
  apply lower_of_entries; intro i hi
  have hi0 : i<1 := hi
  obtain rfl : i=0 := by omega
  norm_num [weight,val,p0,QLaw,PMF.pure_apply]

private def c0 : Array ℕ := #[
  1099511627776, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t0 : Array ℕ := #[
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296,
  2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216,
  8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536,
  32768, 16384, 8192, 4096, 2048, 1024, 512, 256,
  128, 64, 32, 16, 8, 4, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p1 : Array ℕ := #[
  1065151889408, 17179869184, 8589934592, 4294967296, 2147483648, 1073741824, 536870912, 268435456,
  134217728, 67108864, 33554432, 16777216, 8388608, 4194304, 2097152, 1048576,
  524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096,
  2048, 1024, 512, 256, 128, 64, 32, 16,
  8, 4, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc0 : convOK p0 p0 c0=true := by decide +kernel

private theorem tc0 : convOK geom c0 t0=true := by decide +kernel

private theorem pc0 : cutOK t0 p1 4=true := by decide +kernel

private theorem p1_ok : Lower p1 (QLaw 4 1) := by
  rw [show 1= 0+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc0
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p0_ok p0_ok cc0) tc0

private def c1 : Array ℕ := #[
  1031865892864, 33285996544, 16911433728, 8589934592, 4362076160, 2214592512, 1124073472, 570425344,
  289406976, 146800640, 74448896, 37748736, 19136512, 9699328, 4915200, 2490368,
  1261568, 638976, 323584, 163840, 82944, 41984, 21248, 10752,
  5440, 2752, 1392, 704, 356, 180, 91, 46,
  23, 11, 5, 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t1 : Array ℕ := #[
  515932946432, 274609471488, 145760452608, 77175193600, 40768634880, 21491613696, 11307843584, 5939134464,
  3114270720, 1630535680, 852492288, 445120512, 232128512, 120913920, 62914560, 32702464,
  16982016, 8810496, 4567040, 2365440, 1224192, 633088, 327168, 168960,
  87200, 44976, 23184, 11944, 6150, 3165, 1628, 837,
  430, 220, 112, 57, 28, 14, 7, 3,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p2 : Array ℕ := #[
  1054246699008, 21491613696, 11307843584, 5939134464, 3114270720, 1630535680, 852492288, 445120512,
  232128512, 120913920, 62914560, 32702464, 16982016, 8810496, 4567040, 2365440,
  1224192, 633088, 327168, 168960, 87200, 44976, 23184, 11944,
  6150, 3165, 1628, 837, 430, 220, 112, 57,
  28, 14, 7, 3, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc1 : convOK p1 p1 c1=true := by decide +kernel

private theorem tc1 : convOK geom c1 t1=true := by decide +kernel

private theorem pc1 : cutOK t1 p2 4=true := by decide +kernel

private theorem p2_ok : Lower p2 (QLaw 4 2) := by
  rw [show 2= 1+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc1
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p1_ok p1_ok cc1) tc1

private def c2 : Array ℕ := #[
  1010845246464, 41213684736, 22104725760, 11831319552, 6320596864, 3370726272, 1794673824, 954100288,
  506516220, 268548804, 142206447, 75216600, 39740703, 20975447, 11060245, 5826639,
  3066841, 1612883, 847558, 445048, 233523, 122448, 64163, 33600,
  17584, 9197, 4807, 2511, 1311, 682, 354, 183,
  93, 47, 24, 11, 5, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t2 : Array ℕ := #[
  505422623232, 273318153984, 147711439872, 79771379712, 43045988288, 23208357280, 12501515552, 6727807920,
  3617162070, 1942855437, 1042530942, 558873771, 299307237, 160141342, 85600793, 45713716,
  24390278, 13001580, 6924569, 3684808, 1959165, 1040806, 552484, 293042,
  155313, 82255, 43531, 23021, 12166, 6424, 3389, 1786,
  939, 493, 258, 134, 69, 35, 17, 8,
  3, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p3 : Array ℕ := #[
  1049269585088, 23208357280, 12501515552, 6727807920, 3617162070, 1942855437, 1042530942, 558873771,
  299307237, 160141342, 85600793, 45713716, 24390278, 13001580, 6924569, 3684808,
  1959165, 1040806, 552484, 293042, 155313, 82255, 43531, 23021,
  12166, 6424, 3389, 1786, 939, 493, 258, 134,
  69, 35, 17, 8, 3, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc2 : convOK p2 p2 c2=true := by decide +kernel

private theorem tc2 : convOK geom c2 t2=true := by decide +kernel

private theorem pc2 : cutOK t2 p3 4=true := by decide +kernel

private theorem p3_ok : Lower p3 (QLaw 4 3) := by
  rw [show 3= 2+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc2
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p2_ok p2_ok cc2) tc2

private def c3 : Array ℕ := #[
  1001323346091, 44295708746, 24350399980, 13368524131, 7329915133, 4013846234, 2195225896, 1199130364,
  654237425, 356533216, 194077188, 105529362, 57320623, 31102951, 16860074, 9130578,
  4940050, 2670372, 1442222, 778260, 419624, 226074, 121704, 65468,
  35192, 18901, 10143, 5438, 2911, 1556, 830, 440,
  232, 121, 62, 31, 14, 6, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t3 : Array ℕ := #[
  500661673045, 272478690895, 148414545437, 80891534784, 44110724958, 24062285596, 13128755746, 7163943055,
  3909090240, 2132811728, 1163444458, 634486910, 345903766, 188503358, 102681716, 55906147,
  30423098, 16546735, 8994478, 4886369, 2652996, 1439535, 780619, 423043,
  229117, 124009, 67076, 36257, 19584, 10570, 5700, 3070,
  1651, 886, 474, 252, 133, 69, 35, 18,
  8, 4, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p4 : Array ℕ := #[
  1046557169119, 24062285596, 13128755746, 7163943055, 3909090240, 2132811728, 1163444458, 634486910,
  345903766, 188503358, 102681716, 55906147, 30423098, 16546735, 8994478, 4886369,
  2652996, 1439535, 780619, 423043, 229117, 124009, 67076, 36257,
  19584, 10570, 5700, 3070, 1651, 886, 474, 252,
  133, 69, 35, 18, 8, 4, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc3 : convOK p3 p3 c3=true := by decide +kernel

private theorem tc3 : convOK geom c3 t3=true := by decide +kernel

private theorem pc3 : cutOK t3 p4 4=true := by decide +kernel

private theorem p4_ok : Lower p4 (QLaw 4 4) := by
  rw [show 4= 3+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc3
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p3_ok p3_ok cc3) tc3

private def c4 : Array ℕ := #[
  996153092486, 45806805239, 25519494086, 14212462399, 7911966118, 4402363099, 2448203293, 1360654316,
  755734953, 419468056, 232661976, 128955907, 71423461, 39529462, 21861477, 12081376,
  6671637, 3681540, 2030065, 1118606, 615935, 338911, 186350, 102392,
  56219, 30844, 16908, 9259, 5065, 2766, 1507, 818,
  442, 236, 125, 66, 33, 17, 9, 4,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t4 : Array ℕ := #[
  498076546243, 271941675741, 148730584913, 81471523656, 44691744887, 24547053993, 13497628643, 7429141479,
  4092438216, 2255953136, 1244307556, 686631731, 379027596, 209278529, 115570003, 63825689,
  35248663, 19465101, 10747583, 5933094, 3274514, 1806712, 996531, 549461,
  302840, 166842, 91875, 50567, 27816, 15291, 8399, 4608,
  2525, 1380, 752, 409, 221, 119, 64, 34,
  17, 8, 4, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p5 : Array ℕ := #[
  1044912075440, 24547053993, 13497628643, 7429141479, 4092438216, 2255953136, 1244307556, 686631731,
  379027596, 209278529, 115570003, 63825689, 35248663, 19465101, 10747583, 5933094,
  3274514, 1806712, 996531, 549461, 302840, 166842, 91875, 50567,
  27816, 15291, 8399, 4608, 2525, 1380, 752, 409,
  221, 119, 64, 34, 17, 8, 4, 2,
  1, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc4 : convOK p4 p4 c4=true := by decide +kernel

private theorem tc4 : convOK geom c4 t4=true := by decide +kernel

private theorem pc4 : cutOK t4 p5 4=true := by decide +kernel

private theorem p5_ok : Lower p5 (QLaw 4 5) := by
  rw [show 5= 4+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc4
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p4_ok p4_ok cc4) tc4

private def c5 : Array ℕ := #[
  993023827868, 46656192596, 26202749884, 14723130626, 8275846332, 4652985386, 2616440319, 1471320851,
  827338808, 465162991, 261482701, 146950419, 82559333, 46367059, 26030607, 14607513,
  8193580, 4593743, 2574227, 1441807, 807125, 451587, 252524, 141127,
  78824, 43996, 24538, 13673, 7611, 4228, 2344, 1298,
  715, 393, 216, 118, 62, 32, 17, 9,
  4, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t5 : Array ℕ := #[
  496511913934, 271584053265, 148893401574, 81808266100, 45042056216, 24847520801, 13731980560, 7601650705,
  4214494756, 2339828873, 1300655787, 723803103, 403181218, 224774138, 125402372, 70004942,
  39099261, 21846502, 12210364, 6826085, 3816605, 2134096, 1193310, 667218,
  373021, 208508, 116523, 65098, 36354, 20291, 11317, 6307,
  3511, 1952, 1084, 601, 331, 181, 99, 54,
  28, 14, 7, 3, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p6 : Array ℕ := #[
  1043839691089, 24847520801, 13731980560, 7601650705, 4214494756, 2339828873, 1300655787, 723803103,
  403181218, 224774138, 125402372, 70004942, 39099261, 21846502, 12210364, 6826085,
  3816605, 2134096, 1193310, 667218, 373021, 208508, 116523, 65098,
  36354, 20291, 11317, 6307, 3511, 1952, 1084, 601,
  331, 181, 99, 54, 28, 14, 7, 3,
  1, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc5 : convOK p5 p5 c5=true := by decide +kernel

private theorem tc5 : convOK geom c5 t5=true := by decide +kernel

private theorem pc5 : cutOK t5 p6 4=true := by decide +kernel

private theorem p6_ok : Lower p6 (QLaw 4 6) := by
  rw [show 6= 5+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc5
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p5_ok p5_ok cc5) tc5

private def c6 : Array ℕ := #[
  990986610024, 47178816088, 26634890656, 15054157113, 8517277316, 4823071710, 2733178895, 1549815498,
  879243808, 499010271, 283294202, 160862488, 91353504, 51882016, 29464615, 16732126,
  9500464, 5393381, 3061130, 1736958, 985301, 558733, 316724, 179464,
  101642, 57534, 32544, 18396, 10389, 5861, 3303, 1859,
  1042, 581, 324, 180, 97, 52, 27, 13,
  6, 2, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t6 : Array ℕ := #[
  495493305012, 271336060550, 148985475603, 82019816358, 45268546837, 25045809273, 13889494084, 7719654791,
  4299449299, 2399229785, 1341261993, 751062240, 421207872, 236544944, 133004779, 74868452,
  42184458, 23788919, 13425024, 7580991, 4283146, 2420939, 1368831, 774147,
  437894, 247714, 140129, 79262, 44825, 25343, 14323, 8091,
  4566, 2573, 1448, 814, 455, 253, 140, 76,
  40, 21, 11, 5, 2, 1, 0, 0,
  0, 0, 0, 0, 0
]

private def p7 : Array ℕ := #[
  1043103204360, 25045809273, 13889494084, 7719654791, 4299449299, 2399229785, 1341261993, 751062240,
  421207872, 236544944, 133004779, 74868452, 42184458, 23788919, 13425024, 7580991,
  4283146, 2420939, 1368831, 774147, 437894, 247714, 140129, 79262,
  44825, 25343, 14323, 8091, 4566, 2573, 1448, 814,
  455, 253, 140, 76, 40, 21, 11, 5,
  2, 1, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc6 : convOK p6 p6 c6=true := by decide +kernel

private theorem tc6 : convOK geom c6 t6=true := by decide +kernel

private theorem pc6 : cutOK t6 p7 4=true := by decide +kernel

private theorem p7_ok : Lower p7 (QLaw 4 7) := by
  rw [show 7= 6+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc6
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p6_ok p6_ok cc6) tc6

private def c7 : Array ℕ := #[
  989588711441, 47521760113, 26924357493, 15280002605, 8684898357, 4943193859, 2817030772, 1607154942,
  917803028, 524581268, 300051971, 171732523, 98341339, 56338533, 32286603, 18507646,
  10611080, 6084399, 3488977, 2000669, 1147162, 657693, 377001, 216053,
  123780, 70890, 40583, 23221, 13276, 7582, 4325, 2465,
  1400, 792, 447, 249, 136, 74, 40, 20,
  10, 5, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t7 : Array ℕ := #[
  494794355720, 271158057916, 149041207704, 82160605154, 45422751755, 25182972807, 14000001789, 7803578365,
  4360690696, 2442635982, 1371343976, 771538249, 434939794, 245639163, 138962883, 78735264,
  44673172, 25378785, 14433881, 8217275, 4682218, 2669955, 1523478, 869765,
  496772, 283831, 162207, 92714, 52995, 30288, 17306, 9885,
  5642, 3217, 1832, 1040, 588, 331, 185, 102,
  55, 30, 16, 8, 4, 2, 1, 0,
  0, 0, 0, 0, 0
]

private def p8 : Array ℕ := #[
  1042576978249, 25182972807, 14000001789, 7803578365, 4360690696, 2442635982, 1371343976, 771538249,
  434939794, 245639163, 138962883, 78735264, 44673172, 25378785, 14433881, 8217275,
  4682218, 2669955, 1523478, 869765, 496772, 283831, 162207, 92714,
  52995, 30288, 17306, 9885, 5642, 3217, 1832, 1040,
  588, 331, 185, 102, 55, 30, 16, 8,
  4, 2, 1, 0, 0, 0, 0, 0,
  0
]

private theorem cc7 : convOK p7 p7 c7=true := by decide +kernel

private theorem tc7 : convOK geom c7 t7=true := by decide +kernel

private theorem pc7 : cutOK t7 p8 4=true := by decide +kernel

private theorem p8_ok : Lower p8 (QLaw 4 8) := by
  rw [show 8= 7+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc7
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p7_ok p7_ok cc7) tc7

private def c8 : Array ℕ := #[
  988590505198, 47757908200, 27126899331, 15440296584, 8805496792, 5030781371, 2878991089, 1650093388,
  947067335, 544251307, 313118264, 180324134, 103940457, 59958696, 34610739, 19990234,
  11551360, 6677581, 3861365, 2233391, 1291992, 747475, 432462, 250198,
  144734, 83707, 48397, 27972, 16156, 9324, 5376, 3093,
  1774, 1015, 578, 326, 182, 102, 56, 30,
  16, 8, 4, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t8 : Array ℕ := #[
  494295252599, 271026580399, 149076739865, 82258518224, 45532007508, 25281394439, 14080192764, 7865143076,
  4406105205, 2475178256, 1394148260, 787236197, 445588327, 252773511, 143692125, 81841179,
  46696269, 26686925, 15274145, 8753768, 5022880, 2885177, 1658819, 954508,
  549621, 316664, 182530, 105251, 60703, 35013, 20194, 11643,
  6708, 3861, 2219, 1272, 727, 414, 235, 132,
  73, 40, 22, 11, 5, 2, 1, 0,
  0, 0, 0, 0, 0
]

private def p9 : Array ℕ := #[
  1042189098595, 25281394439, 14080192764, 7865143076, 4406105205, 2475178256, 1394148260, 787236197,
  445588327, 252773511, 143692125, 81841179, 46696269, 26686925, 15274145, 8753768,
  5022880, 2885177, 1658819, 954508, 549621, 316664, 182530, 105251,
  60703, 35013, 20194, 11643, 6708, 3861, 2219, 1272,
  727, 414, 235, 132, 73, 40, 22, 11,
  5, 2, 1, 0, 0, 0, 0, 0,
  0
]

private theorem cc8 : convOK p8 p8 c8=true := by decide +kernel

private theorem tc8 : convOK geom c8 t8=true := by decide +kernel

private theorem pc8 : cutOK t8 p9 4=true := by decide +kernel

private theorem p9_ok : Lower p9 (QLaw 4 9) := by
  rw [show 9= 8+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc8
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p8_ok p8_ok cc8) tc8

private def c9 : Array ℕ := #[
  987855052908, 47926721311, 27273559421, 15557695005, 8894789990, 5096333570, 2925864691, 1682930141,
  969692545, 559627370, 323446412, 187191923, 108467061, 62918932, 36533099, 21230725,
  12347250, 7185538, 4183996, 2437402, 1420465, 828065, 482827, 281567,
  164207, 95758, 55834, 32544, 18958, 11035, 6416, 3723,
  2156, 1246, 718, 411, 233, 131, 74, 39,
  20, 10, 5, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t9 : Array ℕ := #[
  493927526454, 270927123882, 149100341651, 82329018328, 45611904159, 25354118864, 14139991777, 7911460959,
  4440576752, 2500102061, 1411774236, 799483079, 453975070, 258447001, 147490050, 84360387,
  48353818, 27769678, 15976837, 9207119, 5313792, 3070928, 1776877, 1029222,
  596714, 346236, 201035, 116789, 67873, 39454, 22935, 13329,
  7742, 4494, 2606, 1508, 870, 500, 287, 163,
  91, 50, 27, 14, 7, 3, 1, 0,
  0, 0, 0, 0, 0
]

private def p10 : Array ℕ := #[
  1041895914474, 25354118864, 14139991777, 7911460959, 4440576752, 2500102061, 1411774236, 799483079,
  453975070, 258447001, 147490050, 84360387, 48353818, 27769678, 15976837, 9207119,
  5313792, 3070928, 1776877, 1029222, 596714, 346236, 201035, 116789,
  67873, 39454, 22935, 13329, 7742, 4494, 2606, 1508,
  870, 500, 287, 163, 91, 50, 27, 14,
  7, 3, 1, 0, 0, 0, 0, 0,
  0
]

private theorem cc9 : convOK p9 p9 c9=true := by decide +kernel

private theorem tc9 : convOK geom c9 t9=true := by decide +kernel

private theorem pc9 : cutOK t9 p10 4=true := by decide +kernel

private theorem p10_ok : Lower p10 (QLaw 4 10) := by
  rw [show 10= 9+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc9
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p9_ok p9_ok cc9) tc9

private def c10 : Array ℕ := #[
  987299332880, 48051065931, 27382730577, 15645902536, 8962481990, 5146468587, 2962033285, 1708495470,
  987467968, 571818942, 331712010, 192740140, 112158857, 65356519, 38131465, 22272277,
  13022125, 7620560, 4463067, 2615639, 1533830, 899892, 528174, 310094,
  182092, 106935, 62795, 36866, 21633, 12687, 7435, 4351,
  2540, 1479, 860, 497, 284, 161, 90, 49,
  26, 13, 6, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t10 : Array ℕ := #[
  493649666440, 270850366185, 149116548381, 82381225458, 45671853724, 25409161155, 14185597220, 7947046345,
  4467257156, 2519538049, 1425625029, 809182584, 460670720, 263013619, 150572542, 86422409,
  49722267, 28671413, 16567240, 9591439, 5562634, 3231263, 1879718, 1094906,
  638499, 372717, 217756, 127311, 74472, 43579, 25507, 14929,
  8734, 5106, 2983, 1740, 1012, 586, 338, 193,
  109, 61, 33, 17, 9, 4, 2, 1,
  0, 0, 0, 0, 0
]

private def p11 : Array ℕ := #[
  1041669660188, 25409161155, 14185597220, 7947046345, 4467257156, 2519538049, 1425625029, 809182584,
  460670720, 263013619, 150572542, 86422409, 49722267, 28671413, 16567240, 9591439,
  5562634, 3231263, 1879718, 1094906, 638499, 372717, 217756, 127311,
  74472, 43579, 25507, 14929, 8734, 5106, 2983, 1740,
  1012, 586, 338, 193, 109, 61, 33, 17,
  9, 4, 2, 1, 0, 0, 0, 0,
  0
]

private theorem cc10 : convOK p10 p10 c10=true := by decide +kernel

private theorem tc10 : convOK geom c10 t10=true := by decide +kernel

private theorem pc10 : cutOK t10 p11 4=true := by decide +kernel

private theorem p11_ok : Lower p11 (QLaw 4 11) := by
  rw [show 11= 10+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc10
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p10_ok p10_ok cc10) tc10

private def c11 : Array ℕ := #[
  986870582852, 48144924705, 27465865006, 15713596788, 9014819823, 5185518964, 2990415253, 1728708475,
  1001629760, 581607736, 338401104, 197266205, 115195043, 67377769, 39467889, 23150472,
  13595978, 7993622, 4704452, 2771138, 1633591, 963646, 568767, 335850,
  198379, 117202, 69249, 40913, 24163, 14263, 8414, 4958,
  2915, 1709, 999, 580, 334, 192, 107, 59,
  32, 16, 9, 4, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t11 : Array ℕ := #[
  493435291426, 270790108065, 149127986535, 82420791661, 45717805742, 25451662353, 14221038803, 7974873639,
  4488251699, 2534929717, 1436665410, 816965807, 466080425, 266729097, 153098493, 88124482,
  50860230, 29426926, 17065689, 9918413, 5776002, 3369824, 1969295, 1152572,
  675475, 396338, 232793, 136853, 80508, 47385, 27899, 16428,
  9671, 5690, 3344, 1962, 1148, 670, 388, 223,
  127, 71, 40, 22, 11, 5, 2, 1,
  0, 0, 0, 0, 0
]

private def p12 : Array ℕ := #[
  1041491983429, 25451662353, 14221038803, 7974873639, 4488251699, 2534929717, 1436665410, 816965807,
  466080425, 266729097, 153098493, 88124482, 50860230, 29426926, 17065689, 9918413,
  5776002, 3369824, 1969295, 1152572, 675475, 396338, 232793, 136853,
  80508, 47385, 27899, 16428, 9671, 5690, 3344, 1962,
  1148, 670, 388, 223, 127, 71, 40, 22,
  11, 5, 2, 1, 0, 0, 0, 0,
  0
]

private theorem cc11 : convOK p11 p11 c11=true := by decide +kernel

private theorem tc11 : convOK geom c11 t11=true := by decide +kernel

private theorem pc11 : cutOK t11 p12 4=true := by decide +kernel

private theorem p12_ok : Lower p12 (QLaw 4 12) := by
  rw [show 12= 11+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc11
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p11_ok p11_ok cc11) tc11

theorem atom0_0 : QLaw 4 0 0 ≤ ENNReal.ofReal (1099511627776/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom0_1 : QLaw 4 0 1 ≤ ENNReal.ofReal (0/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom0_2 : QLaw 4 0 2 ≤ ENNReal.ofReal (0/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom0_3 : QLaw 4 0 3 ≤ ENNReal.ofReal (0/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom1_0 : QLaw 4 1 0 ≤ ENNReal.ofReal (1065151889409/1099511627776) := atom_upper p1 _ p1_ok 0 1065151889409 (by decide) (by decide +kernel)
theorem atom1_1 : QLaw 4 1 1 ≤ ENNReal.ofReal (17179869185/1099511627776) := atom_upper p1 _ p1_ok 1 17179869185 (by decide) (by decide +kernel)
theorem atom1_2 : QLaw 4 1 2 ≤ ENNReal.ofReal (8589934593/1099511627776) := atom_upper p1 _ p1_ok 2 8589934593 (by decide) (by decide +kernel)
theorem atom1_3 : QLaw 4 1 3 ≤ ENNReal.ofReal (4294967297/1099511627776) := atom_upper p1 _ p1_ok 3 4294967297 (by decide) (by decide +kernel)
theorem atom2_0 : QLaw 4 2 0 ≤ ENNReal.ofReal (1054246699020/1099511627776) := atom_upper p2 _ p2_ok 0 1054246699020 (by decide) (by decide +kernel)
theorem atom2_1 : QLaw 4 2 1 ≤ ENNReal.ofReal (21491613708/1099511627776) := atom_upper p2 _ p2_ok 1 21491613708 (by decide) (by decide +kernel)
theorem atom2_2 : QLaw 4 2 2 ≤ ENNReal.ofReal (11307843596/1099511627776) := atom_upper p2 _ p2_ok 2 11307843596 (by decide) (by decide +kernel)
theorem atom2_3 : QLaw 4 2 3 ≤ ENNReal.ofReal (5939134476/1099511627776) := atom_upper p2 _ p2_ok 3 5939134476 (by decide) (by decide +kernel)
theorem atom3_0 : QLaw 4 3 0 ≤ ENNReal.ofReal (1049269585142/1099511627776) := atom_upper p3 _ p3_ok 0 1049269585142 (by decide) (by decide +kernel)
theorem atom3_1 : QLaw 4 3 1 ≤ ENNReal.ofReal (23208357334/1099511627776) := atom_upper p3 _ p3_ok 1 23208357334 (by decide) (by decide +kernel)
theorem atom3_2 : QLaw 4 3 2 ≤ ENNReal.ofReal (12501515606/1099511627776) := atom_upper p3 _ p3_ok 2 12501515606 (by decide) (by decide +kernel)
theorem atom3_3 : QLaw 4 3 3 ≤ ENNReal.ofReal (6727807974/1099511627776) := atom_upper p3 _ p3_ok 3 6727807974 (by decide) (by decide +kernel)
theorem atom4_0 : QLaw 4 4 0 ≤ ENNReal.ofReal (1046557169267/1099511627776) := atom_upper p4 _ p4_ok 0 1046557169267 (by decide) (by decide +kernel)
theorem atom4_1 : QLaw 4 4 1 ≤ ENNReal.ofReal (24062285744/1099511627776) := atom_upper p4 _ p4_ok 1 24062285744 (by decide) (by decide +kernel)
theorem atom4_2 : QLaw 4 4 2 ≤ ENNReal.ofReal (13128755894/1099511627776) := atom_upper p4 _ p4_ok 2 13128755894 (by decide) (by decide +kernel)
theorem atom4_3 : QLaw 4 4 3 ≤ ENNReal.ofReal (7163943203/1099511627776) := atom_upper p4 _ p4_ok 3 7163943203 (by decide) (by decide +kernel)
theorem atom5_0 : QLaw 4 5 0 ≤ ENNReal.ofReal (1044912075772/1099511627776) := atom_upper p5 _ p5_ok 0 1044912075772 (by decide) (by decide +kernel)
theorem atom5_1 : QLaw 4 5 1 ≤ ENNReal.ofReal (24547054325/1099511627776) := atom_upper p5 _ p5_ok 1 24547054325 (by decide) (by decide +kernel)
theorem atom5_2 : QLaw 4 5 2 ≤ ENNReal.ofReal (13497628975/1099511627776) := atom_upper p5 _ p5_ok 2 13497628975 (by decide) (by decide +kernel)
theorem atom5_3 : QLaw 4 5 3 ≤ ENNReal.ofReal (7429141811/1099511627776) := atom_upper p5 _ p5_ok 3 7429141811 (by decide) (by decide +kernel)
theorem atom6_0 : QLaw 4 6 0 ≤ ENNReal.ofReal (1043839691795/1099511627776) := atom_upper p6 _ p6_ok 0 1043839691795 (by decide) (by decide +kernel)
theorem atom6_1 : QLaw 4 6 1 ≤ ENNReal.ofReal (24847521507/1099511627776) := atom_upper p6 _ p6_ok 1 24847521507 (by decide) (by decide +kernel)
theorem atom6_2 : QLaw 4 6 2 ≤ ENNReal.ofReal (13731981266/1099511627776) := atom_upper p6 _ p6_ok 2 13731981266 (by decide) (by decide +kernel)
theorem atom6_3 : QLaw 4 6 3 ≤ ENNReal.ofReal (7601651411/1099511627776) := atom_upper p6 _ p6_ok 3 7601651411 (by decide) (by decide +kernel)
theorem atom7_0 : QLaw 4 7 0 ≤ ENNReal.ofReal (1043103205823/1099511627776) := atom_upper p7 _ p7_ok 0 1043103205823 (by decide) (by decide +kernel)
theorem atom7_1 : QLaw 4 7 1 ≤ ENNReal.ofReal (25045810736/1099511627776) := atom_upper p7 _ p7_ok 1 25045810736 (by decide) (by decide +kernel)
theorem atom7_2 : QLaw 4 7 2 ≤ ENNReal.ofReal (13889495547/1099511627776) := atom_upper p7 _ p7_ok 2 13889495547 (by decide) (by decide +kernel)
theorem atom7_3 : QLaw 4 7 3 ≤ ENNReal.ofReal (7719656254/1099511627776) := atom_upper p7 _ p7_ok 3 7719656254 (by decide) (by decide +kernel)
theorem atom8_0 : QLaw 4 8 0 ≤ ENNReal.ofReal (1042576981228/1099511627776) := atom_upper p8 _ p8_ok 0 1042576981228 (by decide) (by decide +kernel)
theorem atom8_1 : QLaw 4 8 1 ≤ ENNReal.ofReal (25182975786/1099511627776) := atom_upper p8 _ p8_ok 1 25182975786 (by decide) (by decide +kernel)
theorem atom8_2 : QLaw 4 8 2 ≤ ENNReal.ofReal (14000004768/1099511627776) := atom_upper p8 _ p8_ok 2 14000004768 (by decide) (by decide +kernel)
theorem atom8_3 : QLaw 4 8 3 ≤ ENNReal.ofReal (7803581344/1099511627776) := atom_upper p8 _ p8_ok 3 7803581344 (by decide) (by decide +kernel)
theorem atom9_0 : QLaw 4 9 0 ≤ ENNReal.ofReal (1042189104605/1099511627776) := atom_upper p9 _ p9_ok 0 1042189104605 (by decide) (by decide +kernel)
theorem atom9_1 : QLaw 4 9 1 ≤ ENNReal.ofReal (25281400449/1099511627776) := atom_upper p9 _ p9_ok 1 25281400449 (by decide) (by decide +kernel)
theorem atom9_2 : QLaw 4 9 2 ≤ ENNReal.ofReal (14080198774/1099511627776) := atom_upper p9 _ p9_ok 2 14080198774 (by decide) (by decide +kernel)
theorem atom9_3 : QLaw 4 9 3 ≤ ENNReal.ofReal (7865149086/1099511627776) := atom_upper p9 _ p9_ok 3 7865149086 (by decide) (by decide +kernel)
theorem atom10_0 : QLaw 4 10 0 ≤ ENNReal.ofReal (1041895926541/1099511627776) := atom_upper p10 _ p10_ok 0 1041895926541 (by decide) (by decide +kernel)
theorem atom10_1 : QLaw 4 10 1 ≤ ENNReal.ofReal (25354130931/1099511627776) := atom_upper p10 _ p10_ok 1 25354130931 (by decide) (by decide +kernel)
theorem atom10_2 : QLaw 4 10 2 ≤ ENNReal.ofReal (14140003844/1099511627776) := atom_upper p10 _ p10_ok 2 14140003844 (by decide) (by decide +kernel)
theorem atom10_3 : QLaw 4 10 3 ≤ ENNReal.ofReal (7911473026/1099511627776) := atom_upper p10 _ p10_ok 3 7911473026 (by decide) (by decide +kernel)
theorem atom11_0 : QLaw 4 11 0 ≤ ENNReal.ofReal (1041669684370/1099511627776) := atom_upper p11 _ p11_ok 0 1041669684370 (by decide) (by decide +kernel)
theorem atom11_1 : QLaw 4 11 1 ≤ ENNReal.ofReal (25409185337/1099511627776) := atom_upper p11 _ p11_ok 1 25409185337 (by decide) (by decide +kernel)
theorem atom11_2 : QLaw 4 11 2 ≤ ENNReal.ofReal (14185621402/1099511627776) := atom_upper p11 _ p11_ok 2 14185621402 (by decide) (by decide +kernel)
theorem atom11_3 : QLaw 4 11 3 ≤ ENNReal.ofReal (7947070527/1099511627776) := atom_upper p11 _ p11_ok 3 7947070527 (by decide) (by decide +kernel)
theorem atom12_0 : QLaw 4 12 0 ≤ ENNReal.ofReal (1041492031846/1099511627776) := atom_upper p12 _ p12_ok 0 1041492031846 (by decide) (by decide +kernel)
theorem atom12_1 : QLaw 4 12 1 ≤ ENNReal.ofReal (25451710770/1099511627776) := atom_upper p12 _ p12_ok 1 25451710770 (by decide) (by decide +kernel)
theorem atom12_2 : QLaw 4 12 2 ≤ ENNReal.ofReal (14221087220/1099511627776) := atom_upper p12 _ p12_ok 2 14221087220 (by decide) (by decide +kernel)
theorem atom12_3 : QLaw 4 12 3 ≤ ENNReal.ofReal (7974922056/1099511627776) := atom_upper p12 _ p12_ok 3 7974922056 (by decide) (by decide +kernel)
end MomentAtoms
end PathORAMCap


set_option autoImplicit false
open scoped ENNReal BigOperators
namespace PathORAMCap

private theorem correction_term_zero (k g : ℕ) (h : 4 ≤ g+k) :
    ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹ *
      max (1-(7/5:ℝ)^((g:ℤ)+(k:ℤ)-4)) 0) = 0 := by
  have one := one_le_zpow₀ (by norm_num : (1:ℝ) ≤ 7/5)
    (show (0:ℤ) ≤ (g:ℤ)+(k:ℤ)-4 by omega)
  rw [max_eq_right (by linarith),mul_zero,ENNReal.ofReal_zero]

theorem cFun_eq_zero_of_four_le {k : ℕ} (h : 4 ≤ k) : cFun k = 0 := by
  unfold cFun
  apply ENNReal.tsum_eq_zero.mpr
  intro g
  exact correction_term_zero k g (by omega)

private theorem correction_terms (k : ℕ) : cFun k = ∑ g ∈ Finset.range 4,
    ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹ * max (1-(7/5:ℝ)^((g:ℤ)+(k:ℤ)-4)) 0) := by
  apply tsum_eq_sum
  intro g hg
  simp only [Finset.mem_range] at hg
  exact correction_term_zero k g (by omega)

theorem cFun_values : cFun 0 = ENNReal.ofReal (11675/19208) ∧
    cFun 1 = ENNReal.ofReal (653/1372) ∧ cFun 2 = ENNReal.ofReal (31/98) ∧
    cFun 3 = ENNReal.ofReal (1/7) := by
  simp only [correction_terms,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [← ENNReal.ofReal_add]

/-- The correction depends only on the first four atoms of the child law. -/
theorem BFun_finite (h : ℕ) :
    BFun h = ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
      QLaw 4 h i * QLaw 4 h j * cFun (i+j) := by
  unfold BFun
  rw [tsum_eq_sum (s:=Finset.range 4)]
  · apply Finset.sum_congr rfl
    intro i hi
    apply tsum_eq_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [cFun_eq_zero_of_four_le (by omega),mul_zero]
  · intro i hi
    simp only [Finset.mem_range] at hi
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    rw [cFun_eq_zero_of_four_le (by omega),mul_zero]


noncomputable def correctionPoly (x0 x1 x2 x3 : ℝ) : ℝ :=
  (x0*x0*(11675/19208) + x0*x1*(653/1372) + x0*x2*(31/98) + x0*x3*(1/7)) + (x1*x0*(653/1372) + x1*x1*(31/98) + x1*x2*(1/7)) + (x2*x0*(31/98) + x2*x1*(1/7)) + (x3*x0*(1/7))

theorem BFun_le_poly (h : ℕ) (x0 x1 x2 x3 : ℝ)
    (pos0 : 0 ≤ x0) (ub0 : QLaw 4 h 0 ≤ ENNReal.ofReal x0)
    (pos1 : 0 ≤ x1) (ub1 : QLaw 4 h 1 ≤ ENNReal.ofReal x1)
    (pos2 : 0 ≤ x2) (ub2 : QLaw 4 h 2 ≤ ENNReal.ofReal x2)
    (pos3 : 0 ≤ x3) (ub3 : QLaw 4 h 3 ≤ ENNReal.ofReal x3) :
    BFun h ≤ ENNReal.ofReal (correctionPoly x0 x1 x2 x3) := by
  obtain ⟨c0,c1,c2,c3⟩ := cFun_values
  rw [BFun_finite]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd,zero_add,c0,c1,c2,c3]
  simp (disch := positivity) only [correctionPoly,ENNReal.ofReal_add,ENNReal.ofReal_mul]
  gcongr <;> assumption

end PathORAMCap

set_option autoImplicit false
set_option linter.deprecated false
open scoped ENNReal
namespace PathORAMCap
namespace MomentRecurrence
private noncomputable def E (p : PMF ℕ) (f : ℕ → ℝ≥0∞) := ∑' n, p n * f n

private theorem Ebind (p : PMF ℕ) (q : ℕ → PMF ℕ) (f : ℕ → ℝ≥0∞) :
    E (p.bind q) f = ∑' i, p i * E (q i) f := by
  unfold E
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

private theorem Epure (i : ℕ) (f : ℕ → ℝ≥0∞) : E (PMF.pure i) f = f i := by
  simp [E,PMF.pure_apply]

private noncomputable abbrev u : ℝ := 7/5
private noncomputable def W (n : ℕ) := ENNReal.ofReal (u^n)
private noncomputable def deficit (g k : ℕ) := ENNReal.ofReal
    (max (1-u^((g:ℤ)+k-4)) 0)

private theorem splitTerm (n : ℕ) :
    W (n-4) = ENNReal.ofReal (u^n/u^4) + deficit n 0 := by
  rw [W,deficit,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [Nat.cast_zero,add_zero]
  have E : u^((n:ℤ)-4) = u^n/u^4 := by rw [zpow_sub₀ (by norm_num : u ≠ 0)]; simp
  rw [E]
  by_cases h : 4 ≤ n
  · have hn := Nat.sub_add_cancel h
    have eq : u^n/u^4 = u^(n-4) := by
      conv_lhs => lhs; rw [← hn,pow_add]
      field_simp
    rw [eq,max_eq_right (by linarith [one_le_pow₀ (by norm_num : 1 ≤ u) (n:=n-4)])]; ring
  · interval_cases n <;> norm_num [u]

private theorem geomWeight (g : ℕ) : geomHalf g = ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹) := by
  change ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ g) = _
  congr 1
  simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]

private theorem geomMoment : E geomHalf W = ENNReal.ofReal (5/3) := by
  unfold E
  have term (g : ℕ) : geomHalf g * W g =
      ENNReal.ofReal (1/2) * ENNReal.ofReal ((7/10:ℝ)^g) := by
    rw [geomWeight,W,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_succ,mul_inv_rev, mul_assoc,← inv_pow,← mul_pow]
    norm_num [u]
  simp_rw [term]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)),tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem Eadd (p : PMF ℕ) (f t : ℕ → ℝ≥0∞) :
    E p (fun i => f i+t i) = E p f + E p t := by
  simp only [E,mul_add,ENNReal.tsum_add]

private theorem Escale (p : PMF ℕ) (f : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    E p (fun i => f i*c) = E p f*c := by
  simp only [E,← mul_assoc,ENNReal.tsum_mul_right]

private theorem Eswap (p q : PMF ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    E p (fun i => E q (f i)) = E q (fun j => E p (fun i => f i j)) := by
  unfold E
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro j; apply tsum_congr; intro i; ac_rfl

private theorem inner (k : ℕ) :
    E geomHalf (fun g => W (g+k-4)) = W k * ENNReal.ofReal aConst + cFun k := by
  have point (g) : W (g+k-4) = W g * ENNReal.ofReal (u^k/u^4) + deficit g k := by
    rw [splitTerm,W,← ENNReal.ofReal_mul (by positivity),pow_add,mul_div_assoc]
    simp [deficit,Nat.cast_add]
  simp_rw [point]
  rw [Eadd,Escale,geomMoment]
  congr 1
  · rw [W,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold aConst u; ring
  · unfold E cFun
    apply tsum_congr; intro g
    change geomHalf g * deficit g k = _
    rw [geomWeight]
    exact (ENNReal.ofReal_mul (by positivity : 0 ≤ ((2:ℝ)^(g+1))⁻¹)).symm

theorem moment_step (h : ℕ) : QMoment 4 (h+1) (7/5) =
    ENNReal.ofReal aConst * (QMoment 4 h (7/5))^2 + BFun h := by
  let p := QLaw 4 h
  change E (geomHalf.bind (fun g => p.bind (fun i => p.bind (fun j => PMF.pure (g+i+j-4))))) W = _
  simp_rw [Ebind,Epure,Nat.add_assoc]
  change E geomHalf (fun g => E p (fun i => E p (fun j => W (g+(i+j)-4)))) = _
  rw [Eswap]
  simp_rw [Eswap geomHalf p,inner]
  simp_rw [Eadd]
  have factor (i j : ℕ) : W (i+j)*ENNReal.ofReal aConst = W j*(W i*ENNReal.ofReal aConst) := by
    simp only [W,pow_add,ENNReal.ofReal_mul (pow_nonneg (by norm_num : 0 ≤ u) i)]
    rw [mul_comm (ENNReal.ofReal (u^i)) (ENNReal.ofReal (u^j)),mul_assoc]
  simp_rw [factor,Escale]
  have shuffle (i : ℕ) : E p W * (W i * ENNReal.ofReal aConst) =
      W i * (E p W * ENNReal.ofReal aConst) := by ac_rfl
  simp_rw [shuffle,Escale]
  change E p W * (E p W * ENNReal.ofReal aConst) + _ = ENNReal.ofReal aConst * (E p W)^2 + _
  congr 1
  · rw [pow_two]; ac_rfl
  · unfold BFun E
    apply tsum_congr; intro i
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro j; dsimp [p]; ac_rfl

end MomentRecurrence
end PathORAMCap

set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap
open MomentAtoms
private theorem b0 : BFun 0 ≤ ENNReal.ofReal (607819659/1000000000) := by
  apply (BFun_le_poly 0 (1099511627776/1099511627776) (0/1099511627776) (0/1099511627776) (0/1099511627776) (by norm_num) atom0_0 (by norm_num) atom0_1 (by norm_num) atom0_2 (by norm_num) atom0_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b1 : BFun 1 ≤ ENNReal.ofReal (590814517/1000000000) := by
  apply (BFun_le_poly 1 (1065151889409/1099511627776) (17179869185/1099511627776) (8589934593/1099511627776) (4294967297/1099511627776) (by norm_num) atom1_0 (by norm_num) atom1_1 (by norm_num) atom1_2 (by norm_num) atom1_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b2 : BFun 2 ≤ ENNReal.ofReal (292270517/500000000) := by
  apply (BFun_le_poly 2 (1054246699020/1099511627776) (21491613708/1099511627776) (11307843596/1099511627776) (5939134476/1099511627776) (by norm_num) atom2_0 (by norm_num) atom2_1 (by norm_num) atom2_2 (by norm_num) atom2_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b3 : BFun 3 ≤ ENNReal.ofReal (116291433/200000000) := by
  apply (BFun_le_poly 3 (1049269585142/1099511627776) (23208357334/1099511627776) (12501515606/1099511627776) (6727807974/1099511627776) (by norm_num) atom3_0 (by norm_num) atom3_1 (by norm_num) atom3_2 (by norm_num) atom3_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b4 : BFun 4 ≤ ENNReal.ofReal (579699111/1000000000) := by
  apply (BFun_le_poly 4 (1046557169267/1099511627776) (24062285744/1099511627776) (13128755894/1099511627776) (7163943203/1099511627776) (by norm_num) atom4_0 (by norm_num) atom4_1 (by norm_num) atom4_2 (by norm_num) atom4_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b5 : BFun 5 ≤ ENNReal.ofReal (36162489/62500000) := by
  apply (BFun_le_poly 5 (1044912075772/1099511627776) (24547054325/1099511627776) (13497628975/1099511627776) (7429141811/1099511627776) (by norm_num) atom5_0 (by norm_num) atom5_1 (by norm_num) atom5_2 (by norm_num) atom5_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b6 : BFun 6 ≤ ENNReal.ofReal (577867197/1000000000) := by
  apply (BFun_le_poly 6 (1043839691795/1099511627776) (24847521507/1099511627776) (13731981266/1099511627776) (7601651411/1099511627776) (by norm_num) atom6_0 (by norm_num) atom6_1 (by norm_num) atom6_2 (by norm_num) atom6_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b7 : BFun 7 ≤ ENNReal.ofReal (288677751/500000000) := by
  apply (BFun_le_poly 7 (1043103205823/1099511627776) (25045810736/1099511627776) (13889495547/1099511627776) (7719656254/1099511627776) (by norm_num) atom7_0 (by norm_num) atom7_1 (by norm_num) atom7_2 (by norm_num) atom7_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b8 : BFun 8 ≤ ENNReal.ofReal (36061563/62500000) := by
  apply (BFun_le_poly 8 (1042576981228/1099511627776) (25182975786/1099511627776) (14000004768/1099511627776) (7803581344/1099511627776) (by norm_num) atom8_0 (by norm_num) atom8_1 (by norm_num) atom8_2 (by norm_num) atom8_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b9 : BFun 9 ≤ ENNReal.ofReal (576708973/1000000000) := by
  apply (BFun_le_poly 9 (1042189104605/1099511627776) (25281400449/1099511627776) (14080198774/1099511627776) (7865149086/1099511627776) (by norm_num) atom9_0 (by norm_num) atom9_1 (by norm_num) atom9_2 (by norm_num) atom9_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b10 : BFun 10 ≤ ENNReal.ofReal (576498477/1000000000) := by
  apply (BFun_le_poly 10 (1041895926541/1099511627776) (25354130931/1099511627776) (14140003844/1099511627776) (7911473026/1099511627776) (by norm_num) atom10_0 (by norm_num) atom10_1 (by norm_num) atom10_2 (by norm_num) atom10_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b11 : BFun 11 ≤ ENNReal.ofReal (115266967/200000000) := by
  apply (BFun_le_poly 11 (1041669684370/1099511627776) (25409185337/1099511627776) (14185621402/1099511627776) (7947070527/1099511627776) (by norm_num) atom11_0 (by norm_num) atom11_1 (by norm_num) atom11_2 (by norm_num) atom11_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b12 : BFun 12 ≤ ENNReal.ofReal (288102771/500000000) := by
  apply (BFun_le_poly 12 (1041492031846/1099511627776) (25451710770/1099511627776) (14221087220/1099511627776) (7974922056/1099511627776) (by norm_num) atom12_0 (by norm_num) atom12_1 (by norm_num) atom12_2 (by norm_num) atom12_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]

theorem BFun_twelve_bound : BFun 12 < ENNReal.ofReal (57621/100000) :=
  b12.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num))

theorem lemma_4_21_of_moment_step
    (step : ∀ h < 12, QMoment 4 (h+1) (7/5) ≤
      ENNReal.ofReal aConst * (QMoment 4 h (7/5))^2 + BFun h) :

    QMoment 4 12 (7 / 5) < ENNReal.ofReal (111 / 100) ∧ (111 / 100 : ℝ) < 23 / 20 ∧
      BFun 12 < ENNReal.ofReal (57621 / 100000) ∧
      aConst * (23 / 20) ^ 2 + 57621 / 100000 < (23 / 20 : ℝ) := by
  have m0 : QMoment 4 0 (7/5) ≤ ENNReal.ofReal 1 := by simp [QMoment,QLaw,PMF.pure_apply]
  have m1 : QMoment 4 1 (7/5) ≤ ENNReal.ofReal (260416667/250000000) := by
    apply (step 0 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1/1))^2 + ENNReal.ofReal (607819659/1000000000) := by gcongr <;> first | simpa using m0 | exact b0
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m2 : QMoment 4 2 (7/5) ≤ ENNReal.ofReal (1061568651/1000000000) := by
    apply (step 1 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (260416667/250000000))^2 + ENNReal.ofReal (590814517/1000000000) := by gcongr <;> first | exact m1 | exact b1
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m3 : QMoment 4 3 (7/5) ≤ ENNReal.ofReal (67090961/62500000) := by
    apply (step 2 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1061568651/1000000000))^2 + ENNReal.ofReal (292270517/500000000) := by gcongr <;> first | exact m2 | exact b2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m4 : QMoment 4 4 (7/5) ≤ ENNReal.ofReal (1081381869/1000000000) := by
    apply (step 3 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (67090961/62500000))^2 + ENNReal.ofReal (116291433/200000000) := by gcongr <;> first | exact m3 | exact b3
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m5 : QMoment 4 5 (7/5) ≤ ENNReal.ofReal (1087034053/1000000000) := by
    apply (step 4 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1081381869/1000000000))^2 + ENNReal.ofReal (579699111/1000000000) := by gcongr <;> first | exact m4 | exact b4
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m6 : QMoment 4 6 (7/5) ≤ ENNReal.ofReal (1091252119/1000000000) := by
    apply (step 5 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1087034053/1000000000))^2 + ENNReal.ofReal (36162489/62500000) := by gcongr <;> first | exact m5 | exact b5
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m7 : QMoment 4 7 (7/5) ≤ ENNReal.ofReal (218901149/200000000) := by
    apply (step 6 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1091252119/1000000000))^2 + ENNReal.ofReal (577867197/1000000000) := by gcongr <;> first | exact m6 | exact b6
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m8 : QMoment 4 8 (7/5) ≤ ENNReal.ofReal (1097079413/1000000000) := by
    apply (step 7 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (218901149/200000000))^2 + ENNReal.ofReal (288677751/500000000) := by gcongr <;> first | exact m7 | exact b7
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m9 : QMoment 4 9 (7/5) ≤ ENNReal.ofReal (274788999/250000000) := by
    apply (step 8 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1097079413/1000000000))^2 + ENNReal.ofReal (36061563/62500000) := by gcongr <;> first | exact m8 | exact b8
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m10 : QMoment 4 10 (7/5) ≤ ENNReal.ofReal (34401831/31250000) := by
    apply (step 9 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (274788999/250000000))^2 + ENNReal.ofReal (576708973/1000000000) := by gcongr <;> first | exact m9 | exact b9
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m11 : QMoment 4 11 (7/5) ≤ ENNReal.ofReal (275568293/250000000) := by
    apply (step 10 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (34401831/31250000))^2 + ENNReal.ofReal (576498477/1000000000) := by gcongr <;> first | exact m10 | exact b10
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m12 : QMoment 4 12 (7/5) ≤ ENNReal.ofReal (1103461617/1000000000) := by
    apply (step 11 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (275568293/250000000))^2 + ENNReal.ofReal (115266967/200000000) := by gcongr <;> first | exact m11 | exact b11
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  exact ⟨m12.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num)), by norm_num, BFun_twelve_bound, by norm_num [aConst]⟩
end PathORAMCap


set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap
namespace AllHeight
private noncomputable def avg (p : PMF ℕ) (f : ℕ → ℝ≥0∞) := ∑' n, p n * f n

private theorem bind_avg (p : PMF ℕ) (q : ℕ → PMF ℕ) (f : ℕ → ℝ≥0∞) :
    avg (p.bind q) f = ∑' i, p i * avg (q i) f := by
  unfold avg
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

private theorem pure_avg (i : ℕ) (f : ℕ → ℝ≥0∞) : avg (PMF.pure i) f = f i := by
  simp [avg,PMF.pure_apply]

private theorem avg_const (p : PMF ℕ) (x : ℝ≥0∞) : avg p (fun _ => x) = x := by
  simp [avg, ENNReal.tsum_mul_right,p.tsum_coe]

private theorem avg_le (p : PMF ℕ) {f g : ℕ → ℝ≥0∞} (h : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g := ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (h i) _)

private def Rel (R : ℕ → ℕ → Prop) (p q : PMF ℕ) := ∀ f g : ℕ → ℝ≥0∞,
    (∀ i j, R i j → f i ≤ g j) → avg p f ≤ avg q g

private theorem grow {R : ℕ → ℕ → Prop} {x y : ℕ}
    (compat : ∀ g i j a b : ℕ, R i j → R a b → R (g+i+a-4) (g+j+b-4))
    (r : Rel R (QLaw 4 x) (QLaw 4 y)) : Rel R (QLaw 4 (x+1)) (QLaw 4 (y+1)) := by
  intro f t hf
  simp only [QLaw, bind_avg,pure_avg]
  apply ENNReal.tsum_le_tsum; intro g
  apply mul_le_mul_right
  apply r; intro i j hij
  apply r; intro a b hab
  exact hf _ _ (compat g i j a b hij hab)

private theorem fwd (h : ℕ) : Rel (· ≤ ·) (QLaw 4 h) (QLaw 4 (h+1)) := by
  induction h with
  | zero =>
    intro f g hf
    rw [show QLaw 4 0 = PMF.pure 0 by rfl,pure_avg,← avg_const (QLaw 4 (0+1)) (f 0)]
    exact avg_le _ (fun j => hf 0 j (Nat.zero_le j))
  | succ h ih => exact grow (fun _ _ _ _ _ _ _ => by omega) ih

private theorem bwd (h : ℕ) : Rel (· ≥ ·) (QLaw 4 (h+1)) (QLaw 4 h) := by
  induction h with
  | zero =>
    intro f g hf
    rw [show QLaw 4 0 = PMF.pure 0 by rfl,pure_avg,← avg_const (QLaw 4 (0+1)) (g 0)]
    exact avg_le _ (fun j => hf j 0 (Nat.zero_le j))
  | succ h ih => exact grow (fun _ _ _ _ _ _ _ => by omega) ih

theorem moments_mono : Monotone (fun h => QMoment 4 h (7/5)) := by
  apply monotone_nat_of_le_succ; intro h
  apply fwd h; intro i j hij
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by norm_num) hij)

private theorem cost_anti : Antitone cFun := by
  intro i j hij
  apply ENNReal.tsum_le_tsum; intro g
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le_max _ le_rfl
  apply sub_le_sub_left
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem correction_avg (h : ℕ) : BFun h =
    avg (QLaw 4 h) (fun i => avg (QLaw 4 h) (fun j => cFun (i+j))) := by
  simp only [BFun,avg,← ENNReal.tsum_mul_left,mul_assoc]

theorem corrections_anti : Antitone BFun := by
  apply antitone_nat_of_succ_le; intro h
  rw [correction_avg,correction_avg]
  apply bwd h; intro i j hij
  apply bwd h; intro a b hab
  exact cost_anti (by omega : j+b ≤ i+a)

/-- Any rational or real invariant interval certified at height twelve propagates. -/
theorem invariant_moment (r : ℝ) (base : 111/100 ≤ r)
    (stable : aConst*r^2 + 57621/100000 ≤ r) (h : ℕ) : QMoment 4 h (7/5) ≤ ENNReal.ofReal r := by
  obtain ⟨m12,_,b12,_⟩ := lemma_4_21_of_moment_step (fun k _ => (MomentRecurrence.moment_step k).le)
  have hr : 0 ≤ r := by linarith
  have early (k : ℕ) (hk : k ≤ 12) : QMoment 4 k (7/5) ≤ ENNReal.ofReal r :=
    (moments_mono hk).trans (m12.le.trans (ENNReal.ofReal_le_ofReal base))
  induction h with
  | zero => exact early 0 (by decide)
  | succ h ih =>
    by_cases hh : h < 12
    · exact early _ (by omega)
    · have corr := (corrections_anti (show 12 ≤ h by omega)).trans b12.le
      rw [MomentRecurrence.moment_step]
      calc
        _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal r)^2 +
            ENNReal.ofReal (57621/100000) := by gcongr
        _ ≤ _ := by
          rw [← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by norm_num [aConst]),
              ← ENNReal.ofReal_add (mul_nonneg (by norm_num [aConst]) (sq_nonneg r)) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal stable


/-- A slightly smaller invariant interval also closes with the published height-twelve bounds. -/
theorem uniform_moment_sharpened (h : ℕ) : QMoment 4 h (7/5) ≤ ENNReal.ofReal (5721/5000) :=
  invariant_moment _ (by norm_num) (by norm_num [aConst]) h

theorem uniform_moment (h : ℕ) : QMoment 4 h (7/5) ≤ ENNReal.ofReal (23/20) :=
  (uniform_moment_sharpened h).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end AllHeight
end PathORAMCap

open PathORAMCap
theorem solution (h : ℕ) : QMoment 4 h (7 / 5) ≤ ENNReal.ofReal (23 / 20) := AllHeight.uniform_moment h
#print axioms solution
