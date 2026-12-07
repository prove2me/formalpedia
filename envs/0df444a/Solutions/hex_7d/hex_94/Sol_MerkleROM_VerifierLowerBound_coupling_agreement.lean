-- Prove2me | solution 1 for MerkleROM.VerifierLowerBound.coupling_agreement
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:10:21.058422+00:00
-- url     : https://prove2.me/submissions/e57b9af2-de91-47ca-8a54-6698aff51d92

import Definitions.hex_18.hex_29.Def_MerkleROM_VerifierLowerBound_protocol
import Definitions.hex_1a.hex_ee.Def_MerkleROM_VerifierLowerBound_product

set_option autoImplicit false

noncomputable section

namespace MRPAux
open MerkleROM.VerifierLowerBound

lemma prob_eq {A : Type} (μ : PMF A) (P : A → Prop) :
    probability μ P = (μ.toOuterMeasure {a | P a}).toReal := by
  classical
  unfold probability
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext a; simp

lemma prob_congr {A : Type} (μ : PMF A) (P Q : A → Prop) (h : ∀ a ∈ μ.support, (P a ↔ Q a)) :
    probability μ P = probability μ Q := by
  rw [prob_eq, prob_eq]
  congr 1
  refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ ?_
  ext a
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h a h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h a h2).2 h1, h2⟩

lemma prob_mono {A : Type} (μ : PMF A) (P Q : A → Prop) (h : ∀ a ∈ μ.support, P a → Q a) :
    probability μ P ≤ probability μ Q := by
  rw [prob_eq, prob_eq]
  have hne : μ.toOuterMeasure {a | Q a} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans
        (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))))
  refine (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne ?_) hne).2 ?_
  · exact PMF.toOuterMeasure_mono _ fun a ha => h a ha.2 ha.1
  · exact PMF.toOuterMeasure_mono _ fun a ha => h a ha.2 ha.1

variable {X : Type} {lam : ℕ}

lemma card_bits : (Fintype.card (Bits lam) : ENNReal) = 2 ^ lam := by
  simp [Bits]

lemma mem_support_probe {A : Type} (x : X) (next : Bits lam → Tree X (Bits lam) A)
    (tau : A × Table X (Bits lam)) (h : tau ∈ (freshLeaves (.probe x next)).support) :
    ∃ y o, o ∈ (freshLeaves (next y)).support ∧ tau = (o.1, (x, y) :: o.2) := by
  simp only [freshLeaves, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨y, _, o, ho, rfl⟩ := h
  exact ⟨y, o, ho, rfl⟩

/-- A leaf's reply sequence pins it down among the leaves. -/
theorem leaf_unique {A : Type} : ∀ (T : Tree X (Bits lam) A) (tau tau' : A × Table X (Bits lam)),
    tau ∈ (freshLeaves T).support → tau' ∈ (freshLeaves T).support →
    tau.2.map Prod.snd <+: tau'.2.map Prod.snd → tau' = tau
  | .done a, tau, tau', h, h', _ => by
    change tau ∈ (PMF.pure _).support at h
    change tau' ∈ (PMF.pure _).support at h'
    rw [PMF.support_pure, Set.mem_singleton_iff] at h h'
    rw [h, h']
  | .probe x next, tau, tau', h, h', hp => by
    obtain ⟨y, o, ho, rfl⟩ := mem_support_probe x next tau h
    obtain ⟨y', o', ho', rfl⟩ := mem_support_probe x next tau' h'
    simp only [List.map_cons, List.cons_prefix_cons] at hp
    obtain ⟨hy, hp⟩ := hp
    subst hy
    have := leaf_unique (next y) o o' ho ho' hp
    rw [this]

/-- The probability that the reply sequence extends that of a given leaf. -/
theorem leaf_mass {A : Type} : ∀ (T : Tree X (Bits lam) A) (tau : A × Table X (Bits lam)),
    tau ∈ (freshLeaves T).support →
    (freshLeaves T).toOuterMeasure {tau' | tau.2.map Prod.snd <+: tau'.2.map Prod.snd} =
      ((2 ^ lam : ENNReal)⁻¹) ^ tau.2.length
  | .done a, tau, h => by
    change tau ∈ (PMF.pure _).support at h
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    change (PMF.pure _).toOuterMeasure _ = _
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | .probe x next, tau, h => by
    obtain ⟨y0, o, ho, rfl⟩ := mem_support_probe x next tau h
    simp only [freshLeaves]
    rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single y0]
    · rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun out : A × Table X (Bits lam) => (out.1, (x, y0) :: out.2)) ⁻¹'
          {tau' | ((o.1, (x, y0) :: o.2) : A × Table X (Bits lam)).2.map Prod.snd <+:
            tau'.2.map Prod.snd} = {tau' | o.2.map Prod.snd <+: tau'.2.map Prod.snd} := by
        ext out; simp [List.cons_prefix_cons]
      rw [hpre, leaf_mass (next y0) o ho, PMF.uniformOfFintype_apply, card_bits]
      simp [pow_succ, mul_comm]
    · intro y hy
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun out : A × Table X (Bits lam) => (out.1, (x, y) :: out.2)) ⁻¹'
          {tau' | ((o.1, (x, y0) :: o.2) : A × Table X (Bits lam)).2.map Prod.snd <+:
            tau'.2.map Prod.snd} = ∅ := by
        ext out
        simp only [Set.mem_preimage, Set.mem_setOf_eq, List.map_cons, List.cons_prefix_cons,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h.symm hy
      rw [hpre]; simp

lemma weightLaw_apply (w : Bits lam → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hpos : 0 < ∑ z, w z) (a : Bits lam) :
    ((weightLaw w) a).toReal = w a / ∑ z, w z := by
  classical
  have hsum : (∑' z, ENNReal.ofReal (w z)) = ENNReal.ofReal (∑ z, w z) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun z _ => hw0 z]
  have h1 : (∑' z, ENNReal.ofReal (w z)) ≠ 0 := by
    rw [hsum]; exact (ENNReal.ofReal_pos.2 hpos).ne'
  have h2 : (∑' z, ENNReal.ofReal (w z)) ≠ ⊤ := by rw [hsum]; exact ENNReal.ofReal_ne_top
  unfold weightLaw
  simp only
  rw [dif_pos ⟨h1, h2⟩, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hsum,
    ENNReal.toReal_ofReal (hw0 a), ENNReal.toReal_ofReal hpos.le, div_eq_mul_inv]

lemma greedy_val (muV : Bits lam → ℝ) (y : Bits lam) (h0 : ∀ z, 0 ≤ muV z) (hy : 0 < muV y)
    (hsum : ∑ z, muV z ≤ 1) :
    ((greedyRealReply muV y) y).toReal = min ((2 : ℝ) ^ (-(lam : ℤ)) / muV y) 1 := by
  classical
  set u : ℝ := (2 : ℝ) ^ (-(lam : ℤ)) with hu
  have hu0 : 0 < u := by positivity
  have hcard : (Fintype.card (Bits lam) : ℝ) * u = 1 := by
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hu]
    push_cast
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  set deficit : Bits lam → ℝ := fun z => max 0 (u - muV z) with hdef
  set Z := ∑ z, deficit z with hZ
  set agree := min 1 (u / muV y) with hagree
  have hag0 : 0 < agree := lt_min one_pos (div_pos hu0 hy)
  have hag1 : agree ≤ 1 := min_le_left _ _
  have hd0 : ∀ z, 0 ≤ deficit z := fun z => le_max_left _ _
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun z _ => hd0 z
  set w : Bits lam → ℝ := fun z => (if z = y then agree else 0) + (1 - agree) * deficit z / Z with hw
  have hgr : greedyRealReply muV y = weightLaw w := rfl
  have hw0 : ∀ z, 0 ≤ w z := by
    intro z; simp only [hw]
    have : 0 ≤ (1 - agree) * deficit z / Z :=
      div_nonneg (mul_nonneg (by linarith) (hd0 z)) hZ0
    split_ifs <;> linarith
  have hwsum : ∑ z, w z = agree + (1 - agree) * Z / Z := by
    simp only [hw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hgr, weightLaw_apply w hw0 _ y]
  · rcases hZ0.lt_or_eq with hZp | hZz
    · rw [hwsum, mul_div_assoc, div_self hZp.ne', mul_one, add_sub_cancel, div_one]
      simp only [hw, if_pos rfl, if_true, ite_true]
      by_cases hle : 1 ≤ u / muV y
      · have : agree = 1 := min_eq_left hle
        rw [this, sub_self, zero_mul, zero_div, add_zero, min_eq_right hle]
      · push Not at hle
        have hag : agree = u / muV y := min_eq_right hle.le
        have hdy : deficit y = 0 := by
          simp only [hdef]
          have : u < muV y := by rwa [div_lt_one hy] at hle
          exact max_eq_left (by linarith)
        rw [hdy, mul_zero, zero_div, add_zero, hag, min_eq_left hle.le]
    · -- Z = 0 forces muV = u everywhere, so agree = 1
      have hall : ∀ z, deficit z = 0 := fun z =>
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hd0 z).1 hZz.symm z (Finset.mem_univ z)
      have hge : ∀ z, u ≤ muV z := by
        intro z; have h1 := hall z; simp only [hdef] at h1
        have h2 := le_max_right 0 (u - muV z); linarith
      have hyu : muV y = u := by
        by_contra hne
        have hlt : u < muV y := lt_of_le_of_ne (hge y) (Ne.symm hne)
        have : ∑ z, u < ∑ z, muV z :=
          Finset.sum_lt_sum (fun z _ => hge z) ⟨y, Finset.mem_univ _, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at this
        linarith
      have hag : agree = 1 := by rw [hagree, hyu, div_self hu0.ne', min_self]
      rw [hwsum, ← hZz]
      simp only [hw, if_pos rfl, hag, ← hZz, sub_self, zero_mul, div_zero, add_zero, hyu,
        div_self hu0.ne', min_self, div_one]
  · calc (0 : ℝ) < w y := by
          simp only [hw, if_pos rfl, if_true, ite_true]
          have : 0 ≤ (1 - agree) * deficit y / Z :=
            div_nonneg (mul_nonneg (by linarith) (hd0 y)) hZ0
          linarith
      _ ≤ ∑ z, w z := Finset.single_le_sum (fun z _ => hw0 z) (Finset.mem_univ y)

variable {t : ℕ}

lemma om_ne_top {A : Type} (μ : PMF A) (s : Set A) : μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans
      (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))))

lemma prefixMass_nonneg (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) (v : List (Bits lam)) : 0 ≤ prefixMass D V k v := by
  unfold prefixMass probability; exact ENNReal.toReal_nonneg

lemma mu_nonneg (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) (v : List (Bits lam)) (y : Bits lam) : 0 ≤ mu D V k v y :=
  div_nonneg (prefixMass_nonneg D V k _) (prefixMass_nonneg D V k _)

lemma prefixMass_pos (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (tau : ProductLeaf X lam t) (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau)
    (v : List (Bits lam)) (hv : v <+: tau.2.map Prod.snd) : 0 < prefixMass D V k v := by
  unfold prefixMass
  rw [prob_eq]
  refine ENNReal.toReal_pos ?_ (om_ne_top _ _)
  have hle : (freshLeaves D) tau ≤ (freshLeaves D).toOuterMeasure
      {a | GoodLeaf V k a ∧ v <+: a.2.map Prod.snd} := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    exact (freshLeaves D).toOuterMeasure.mono (Set.singleton_subset_iff.2 ⟨hgood, hv⟩)
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 htau)) hle).ne'

lemma sum_prefixMass_le (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) (v : List (Bits lam)) :
    ∑ z, prefixMass D V k (v ++ [z]) ≤ prefixMass D V k v := by
  classical
  simp only [prefixMass, prob_eq]
  rw [← ENNReal.toReal_sum (fun z _ => om_ne_top _ _)]
  refine ENNReal.toReal_mono (om_ne_top _ _) ?_
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h : ∃ z0, GoodLeaf V k a ∧ (v ++ [z0]) <+: a.2.map Prod.snd
  · obtain ⟨z0, hg, hz0⟩ := h
    rw [Finset.sum_eq_single z0]
    · apply le_of_eq
      rw [Set.indicator_of_mem (show a ∈ {a : ProductLeaf X lam t | GoodLeaf V k a ∧
          (v ++ [z0]) <+: a.2.map Prod.snd} from ⟨hg, hz0⟩),
        Set.indicator_of_mem (show a ∈ {a : ProductLeaf X lam t | GoodLeaf V k a ∧
          v <+: a.2.map Prod.snd} from ⟨hg, (List.prefix_append _ _).trans hz0⟩)]
    · intro z _ hz
      apply Set.indicator_of_notMem
      rintro ⟨_, hz'⟩
      apply hz
      have h1 := List.prefix_of_prefix_length_le hz' hz0 (by simp)
      have h2 := h1.eq_of_length (by simp)
      simpa using h2
    · intro h; exact absurd (Finset.mem_univ z0) h
  · push Not at h
    rw [Finset.sum_eq_zero]
    · simp
    intro z _
    apply Set.indicator_of_notMem
    rintro ⟨hg, hz⟩
    exact h z hg hz

lemma sum_mu_le (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) (v : List (Bits lam)) (hv : 0 < prefixMass D V k v) :
    ∑ z, mu D V k v z ≤ 1 := by
  simp only [mu]
  rw [← Finset.sum_div, div_le_one hv]
  exact sum_prefixMass_le D V k v

theorem realAlong_keys (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) : ∀ (L : Table X (Bits lam)) (v : List (Bits lam)) (R : Table X (Bits lam)),
    R ∈ (realAlong D V k v L).support → R.map Prod.fst = L.map Prod.fst
  | [], v, R, h => by
    change R ∈ (PMF.pure _).support at h
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | (q, y) :: rest, v, R, h => by
    simp only [realAlong, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
    obtain ⟨z, _, tl, htl, rfl⟩ := h
    simp [realAlong_keys D V k rest _ tl htl]

lemma lookup_nodup {Y : Type} [BEq X] [LawfulBEq X] : ∀ (R : List (X × Y)) (i : ℕ)
    (hi : i < R.length), (R.map Prod.fst).Nodup → R.lookup (R[i]).1 = some (R[i]).2
  | [], i, hi, _ => absurd hi (by simp)
  | (a, b) :: R, 0, _, _ => by simp [List.lookup]
  | (a, b) :: R, i+1, hi, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hi' : i < R.length := by simpa using hi
    have hne : (R[i]).1 ≠ a := by
      intro h; apply hnd.1; rw [← h]; exact List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩
    simp only [List.getElem_cons_succ, List.lookup]
    rw [beq_false_of_ne hne]
    exact lookup_nodup R i hi' hnd.2

/-- Agreement event on a set of positions, phrased via reply lists. -/
def Fev (P : ℕ → Prop) (L R : Table X (Bits lam)) : Prop :=
  ∀ i, P i → ∀ y, (L.map Prod.snd)[i]? = some y → (R.map Prod.snd)[i]? = some y

open Classical in
theorem realAlong_prod (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) : ∀ (L : Table X (Bits lam)) (v : List (Bits lam)) (P : ℕ → Prop),
    (realAlong D V k v L).toOuterMeasure {R | Fev P L R} =
      ∏ i : Fin L.length, (if P i.val then
        greedyRealReply (mu D V k (v ++ (L.map Prod.snd).take i.val)) (L[i.val]).2 (L[i.val]).2
        else 1)
  | [], v, P => by
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty]
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro R hR
    change R ∈ (PMF.pure _).support at hR
    rw [PMF.support_pure, Set.mem_singleton_iff] at hR
    subst hR
    intro i _ y hy
    simp at hy
  | (q, y) :: rest, v, P => by
    have hpre : ∀ z, (fun tail => (q, z) :: tail) ⁻¹' {R | Fev P ((q, y) :: rest) R} =
        if (P 0 → z = y) then {R | Fev (fun i => P (i+1)) rest R} else ∅ := by
      intro z
      ext tail
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Fev]
      split_ifs with hz
      · simp only [Set.mem_setOf_eq]
        constructor
        · intro h i hi y' hy'
          simpa using h (i+1) hi y' (by simpa using hy')
        · intro h i hi y' hy'
          cases i with
          | zero =>
            simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hy' ⊢
            rw [hz hi, hy']
          | succ i =>
            simpa using h i hi y' (by simpa using hy')
      · simp only [Set.mem_empty_iff_false, iff_false]
        push Not at hz
        intro h
        have := h 0 hz.1 y (by simp)
        simp at this
        exact hz.2 this
    have IH := realAlong_prod D V k rest (v ++ [y]) (fun i => P (i+1))
    simp only [realAlong]
    rw [PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply, hpre]
    show _ = ∏ i : Fin (rest.length + 1), _
    rw [Fin.prod_univ_succ]
    have hR : (∏ i : Fin rest.length, (if P (Fin.succ i).val then
        greedyRealReply (mu D V k (v ++ (((q, y) :: rest).map Prod.snd).take (Fin.succ i).val))
          (((q, y) :: rest)[(Fin.succ i).val]).2 (((q, y) :: rest)[(Fin.succ i).val]).2 else 1))
        = (realAlong D V k (v ++ [y]) rest).toOuterMeasure {R | Fev (fun i => P (i+1)) rest R} := by
      rw [IH]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [List.take_succ_cons, List.append_assoc]
    rw [hR]
    by_cases h0 : P 0
    · rw [tsum_eq_single y]
      · simp [h0]
      · intro z hz
        simp [h0, hz]
    · simp only [h0, false_imp_iff, if_true, Fin.val_zero, if_false, one_mul]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma coupled_apply (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam)
    (k : ℕ) (tau : ProductLeaf X lam t) (E : Table X (Bits lam) → Prop) :
    (coupledLeaves D V k).toOuterMeasure {z | z.1 = tau ∧ E z.2} =
      idealLeaves D V k tau * (realAlong D V k [] tau.2).toOuterMeasure {R | E R} := by
  unfold coupledLeaves
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single tau]
  · rw [PMF.toOuterMeasure_map_apply]
    have hp : (fun R => (tau, R)) ⁻¹'
        {z : ProductLeaf X lam t × Table X (Bits lam) | z.1 = tau ∧ E z.2} = {R | E R} := by
      ext R; simp
    rw [hp]
  · intro tau' hne
    rw [PMF.toOuterMeasure_map_apply]
    have : (fun R => (tau', R)) ⁻¹'
        {z : ProductLeaf X lam t × Table X (Bits lam) | z.1 = tau ∧ E z.2} = ∅ := by
      ext R; simp [hne]
    rw [this]; simp



theorem main_ca (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (hD : ProductNormalized D) (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau)
    (I : Finset (Fin tau.2.length)) :
    conditionalAgreement D V k tau I =
      ∏ i ∈ I, min ((2 : ℝ)^(-(lam : ℤ)) /
        mu D V k ((tau.2.map Prod.snd).take i.val) (tau.2[i.val]).2) 1 := by
  classical
  obtain ⟨hnd, -⟩ := hD tau htau
  have hid : idealLeaves D V k tau ≠ 0 := by
    unfold idealLeaves
    rw [dif_pos ⟨tau, hgood, htau⟩]
    exact (PMF.filter_apply_ne_zero_iff _ tau).2 ⟨hgood, htau⟩
  have hidt : idealLeaves D V k tau ≠ ⊤ := PMF.apply_ne_top _ _
  set P : ℕ → Prop := fun i => ∃ j ∈ I, j.val = i with hP
  have hev : ∀ R ∈ (realAlong D V k [] tau.2).support,
      ((∀ i ∈ I, defaultTableOracle R (tau.2[i.val]).1 = (tau.2[i.val]).2) ↔ Fev P tau.2 R) := by
    intro R hR
    have hk := realAlong_keys D V k tau.2 [] R hR
    have hlen : R.length = tau.2.length := by simpa using congrArg List.length hk
    have hkey : ∀ i (hi : i < tau.2.length), (R[i]'(by rw [hlen]; exact hi)).1 = (tau.2[i]).1 := by
      intro i hi
      have := congrArg (fun l => l[i]?) hk
      simpa [hi, hlen] using this
    have hnd' : (R.map Prod.fst).Nodup := hk ▸ hnd
    have hval : ∀ i (hi : i < tau.2.length),
        defaultTableOracle R (tau.2[i]).1 = (R[i]'(by rw [hlen]; exact hi)).2 := by
      intro i hi
      unfold defaultTableOracle
      rw [← hkey i hi, lookup_nodup R i _ hnd']
      rfl
    constructor
    · rintro h i ⟨j, hj, rfl⟩ y hy
      have := h j hj
      rw [hval] at this
      simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some,
        Option.some.injEq] at hy
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt)]
      simp [this, hy]
    · intro h i hi
      rw [hval]
      have := h i.val ⟨i, hi, rfl⟩ (tau.2[i.val]).2 (by simp [List.getElem?_eq_getElem i.isLt])
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)] at this
      simpa using this
  have hnum : probability (coupledLeaves D V k) (fun z => z.1 = tau ∧
      ∀ i ∈ I, defaultTableOracle z.2 (tau.2[i.val]).1 = (tau.2[i.val]).2)
      = (idealLeaves D V k tau).toReal *
        ((realAlong D V k [] tau.2).toOuterMeasure {R | Fev P tau.2 R}).toReal := by
    rw [prob_eq, coupled_apply D V k tau
      (fun R => ∀ i ∈ I, defaultTableOracle R (tau.2[i.val]).1 = (tau.2[i.val]).2),
      ENNReal.toReal_mul]
    congr 2
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext R
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hev R h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hev R h2).2 h1, h2⟩
  have hden : probability (coupledLeaves D V k) (fun z => z.1 = tau) =
      (idealLeaves D V k tau).toReal := by
    rw [prob_congr _ _ (fun z => z.1 = tau ∧ True) (fun a _ => by simp), prob_eq,
      coupled_apply D V k tau (fun _ => True)]
    have h1 : (realAlong D V k [] tau.2).toOuterMeasure {R | True} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (fun R _ => trivial)
    rw [h1, mul_one]
  unfold conditionalAgreement
  rw [hnum, hden, mul_div_cancel_left₀ _ (ENNReal.toReal_pos hid hidt).ne']
  rw [realAlong_prod, ENNReal.toReal_prod]
  rw [← Finset.univ_inter I, ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hPi : P i.val ↔ i ∈ I := ⟨fun ⟨j, hj, hji⟩ => (Fin.ext hji) ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  by_cases hi : i ∈ I
  · rw [if_pos (hPi.2 hi), if_pos hi, List.nil_append]
    have hv : 0 < prefixMass D V k ((tau.2.map Prod.snd).take i.val) :=
      prefixMass_pos D V k tau htau hgood _ (List.take_prefix _ _)
    have hpre : (tau.2.map Prod.snd).take i.val ++ [(tau.2[i.val]).2] <+: tau.2.map Prod.snd := by
      have hi' : i.val < (tau.2.map Prod.snd).length := by simp
      have := List.take_prefix (i.val+1) (tau.2.map Prod.snd)
      rwa [List.take_succ, List.getElem?_eq_getElem hi', List.getElem_map,
        Option.toList_some] at this
    apply greedy_val
    · exact fun z => mu_nonneg D V k _ z
    · exact div_pos (prefixMass_pos D V k tau htau hgood _ hpre) hv
    · exact sum_mu_le D V k _ hv
  · rw [if_neg (mt hPi.1 hi), if_neg hi]
    simp

end MRPAux

open MerkleROM.VerifierLowerBound in
theorem solution {X : Type} {lam t : ℕ}
    (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (hD : ProductNormalized D) (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau)
    (I : Finset (Fin tau.2.length)) :
    conditionalAgreement D V k tau I =
      ∏ i ∈ I, min ((2 : ℝ)^(-(lam : ℤ)) /
        mu D V k ((tau.2.map Prod.snd).take i.val) (tau.2[i.val]).2) 1 :=
  MRPAux.main_ca D V k hD tau htau hgood I

