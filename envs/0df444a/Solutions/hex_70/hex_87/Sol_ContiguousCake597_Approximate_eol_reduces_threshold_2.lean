-- Prove2me | solution 2 for ContiguousCake597.Approximate.eol_reduces_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:32:27.387438+00:00
-- url     : https://prove2.me/submissions/8ecbb79e-6fc7-4b47-830a-093e97f7a892

import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Theorems.hex_88.hex_d7.Thm_ContiguousCake597_Approximate_HD_lam_impl
import Theorems.hex_fa.hex_8e.Thm_ContiguousCake597_Approximate_HD_mat_impl_wf
import Theorems.hex_2a.hex_d4.Thm_ContiguousCake597_Approximate_HD_dec_impl
import Theorems.hex_9c.hex_c4.Thm_ContiguousCake597_Approximate_HD_baseCol_L
import Theorems.hex_1e.hex_32.Thm_ContiguousCake597_Approximate_HD_baseCol_valid
import Theorems.hex_a3.hex_b5.Thm_ContiguousCake597_Approximate_HD_baseCol_sound
import Theorems.hex_58.hex_13.Thm_ContiguousCake597_Approximate_HD_eolGraph_end
import Theorems.hex_e8.hex_62.Thm_ContiguousCake597_Approximate_HD_plSS_boundary
import Theorems.hex_2f.hex_45.Thm_ContiguousCake597_Approximate_HD_plSS_sound
import Theorems.hex_e5.hex_d0.Thm_ContiguousCake597_Approximate_HD_kcompile_deg
import Theorems.hex_28.hex_50.Thm_ContiguousCake597_Approximate_HD_kcompile_sound
import Theorems.hex_8d.hex_04.Thm_ContiguousCake597_Approximate_HD_pcNet_wf
import Theorems.hex_f7.hex_fc.Thm_ContiguousCake597_Approximate_HD_pcNet_sound
import Theorems.hex_44.hex_c4.Thm_ContiguousCake597_Approximate_HD_foldAll_w
import Theorems.hex_fb.hex_87.Thm_ContiguousCake597_Approximate_HD_foldAll_boundary
import Theorems.hex_35.hex_b0.Thm_ContiguousCake597_Approximate_HD_foldAll_sound
import Theorems.hex_d3.hex_71.Thm_ContiguousCake597_Approximate_MEM_eol_instance_tool
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_b7.hex_78.Def_HZTractability_ThresholdDeg2

namespace ContiguousCake597.Approximate.HTInj
open QAlgorithms.LocalHamiltonian

def PF {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b (x y : List Bool), enc a ++ x = enc b ++ y → a = b ∧ x = y

theorem bits_eq_nil : ∀ n : ℕ, n.bits = [] → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    have h2 := Nat.bodd_eq_bits_head n
    have h4 := Nat.div2_bits_eq_tail n
    have hb := Nat.bodd_add_div2 n
    rw [h] at h2 h4
    simp only [List.headI_nil, List.tail_nil] at h2 h4
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact h0
    · have := ih n.div2 (by rw [Nat.div2_val]; omega) h4
      rw [this, h2] at hb; simp at hb; omega

theorem bits_inj : ∀ a b : ℕ, a.bits = b.bits → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    have h1 := Nat.bodd_eq_bits_head a
    have h2 := Nat.bodd_eq_bits_head b
    have h3 := Nat.div2_bits_eq_tail a
    have h4 := Nat.div2_bits_eq_tail b
    have ha := Nat.bodd_add_div2 a
    have hb := Nat.bodd_add_div2 b
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [Nat.zero_bits] at h
      exact (bits_eq_nil b h.symm).symm
    · have hd : a.div2 = b.div2 := by
        apply ih a.div2 (by rw [Nat.div2_val]; omega)
        rw [h3, h4, h]
      have he : a.bodd = b.bodd := by rw [h1, h2, h]
      rw [← ha, ← hb, hd, he]

private def pr (β : Bool) : List Bool := [true, β]

theorem core : ∀ (l1 l2 : List Bool) (x y : List Bool),
    l1.flatMap pr ++ ([false, false] ++ x) = l2.flatMap pr ++ ([false, false] ++ y) →
      l1 = l2 ∧ x = y := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 x y h
    cases l2 with
    | nil => simpa using h
    | cons b l2 => simp [pr] at h
  | cons a l1 ih =>
    intro l2 x y h
    cases l2 with
    | nil => simp [pr] at h
    | cons b l2 =>
      simp only [List.flatMap_cons, pr, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih l2 x y h
      exact ⟨rfl, rfl⟩

theorem pf_encBin : PF encBin := by
  intro a b x y h
  simp only [encBin, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := core _ _ x y h
  exact ⟨bits_inj a b h1, h2⟩

theorem pf_encInt : PF encInt := by
  intro a b x y h
  simp only [encInt, List.append_assoc] at h
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb] at h
  · obtain ⟨h1, h2⟩ := pf_encBin _ _ _ _ h
    refine ⟨?_, h2⟩
    rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3 <;> omega
  · obtain ⟨h1, h2⟩ := pf_encBin _ _ _ _ h
    refine ⟨?_, h2⟩
    rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3 <;> omega

theorem pf_encRat : PF encRat := by
  intro a b x y h
  simp only [encRat, List.append_assoc] at h
  obtain ⟨h1, h⟩ := pf_encInt _ _ _ _ h
  obtain ⟨h2, h⟩ := pf_encBin _ _ _ _ h
  exact ⟨Rat.ext h1 h2, h⟩

theorem pf_flatMap {α : Type} {f : α → List Bool} (hf : PF f) :
    ∀ (l1 l2 : List α) (x y : List Bool), l1.length = l2.length →
      l1.flatMap f ++ x = l2.flatMap f ++ y → l1 = l2 ∧ x = y := by
  intro l1
  induction l1 with
  | nil => intro l2 x y hl h; cases l2 <;> simp_all
  | cons a l1 ih =>
    intro l2 x y hl h
    cases l2 with
    | nil => simp at hl
    | cons b l2 =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := hf _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih l2 x y (by simpa using hl) h'
      exact ⟨rfl, rfl⟩

theorem flat_eq {n : ℕ} (u u' : Fin n → Fin n → ℚ)
    (h : (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => encRat (u i j))) =
      (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => encRat (u' i j)))) :
    u = u' := by
  have key : ∀ (l : List (Fin n × Fin n)),
      l.flatMap (fun p => encRat (u p.1 p.2)) = l.flatMap (fun p => encRat (u' p.1 p.2)) →
      ∀ p ∈ l, u p.1 p.2 = u' p.1 p.2 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl p hp
      simp only [List.flatMap_cons] at hl
      obtain ⟨h1, h2⟩ := pf_encRat _ _ _ _ hl
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact ih h2 p hp
  have e : ∀ (v : Fin n → Fin n → ℚ),
      (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => encRat (v i j))) =
        ((List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))).flatMap
          (fun p => encRat (v p.1 p.2)) := by
    intro v
    rw [List.flatMap_assoc]
    congr 1; funext i
    rw [List.flatMap_map]
  rw [e u, e u'] at h
  funext i j
  exact key _ h (i, j) (by simp)

theorem encRatMatrix_inj (n n' : ℕ) (u : Fin n → Fin n → ℚ) (u' : Fin n' → Fin n' → ℚ)
    (h : CardinalMatching.encRatMatrix n u = CardinalMatching.encRatMatrix n' u') :
    ∃ e : n = n', u' = e ▸ u := by
  unfold CardinalMatching.encRatMatrix at h
  obtain ⟨rfl, h2⟩ := pf_encBin _ _ _ _ h
  exact ⟨rfl, (flat_eq u u' h2).symm⟩

end ContiguousCake597.Approximate.HTInj

namespace ContiguousCake597.Approximate.HTGlue
open ContiguousCake597.Approximate.HD

theorem graph_thrMat (G : HZTractability.ThrGraph) :
    HZTractability.graphOfMatrix G.n (thrMat G) = G := by
  cases G with
  | mk n adj =>
    simp only [HZTractability.graphOfMatrix, thrMat, HZTractability.ThrGraph.mk.injEq, true_and]
    apply heq_of_eq
    funext u v
    by_cases h : adj u v = true <;> simp [h]

theorem thr_transfer (κ : ℝ) (G : HZTractability.ThrGraph) (z : Fin G.n → ℝ)
    (h : HZTractability.IsThresholdSol κ (HZTractability.graphOfMatrix G.n (thrMat G)) z) :
    HZTractability.IsThresholdSol κ G z := by
  have key : ∀ u v : Fin G.n, decide (thrMat G u v = 1) = G.adj u v := by
    intro u v
    simp only [thrMat]
    by_cases h : G.adj u v = true <;> simp [h]
  simp only [HZTractability.IsThresholdSol, HZTractability.graphOfMatrix, key] at h
  exact h

theorem dec_decQ (q : ℚ) : dec (((1/12 : ℚ) : ℝ)) (q : ℝ) = decQ (1/12) q := by
  unfold dec decQ
  have h1 : ((q : ℝ) ≤ ((1/12 : ℚ) : ℝ)) ↔ q ≤ 1/12 := by exact_mod_cast Iff.rfl
  have h2 : (1 - ((1/12 : ℚ) : ℝ) ≤ (q : ℝ)) ↔ 1 - 1/12 ≤ q := by
    constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
  by_cases a : q ≤ 1/12
  · rw [if_pos (h1.mpr a), if_pos a]
  · rw [if_neg (fun h => a (h1.mp h)), if_neg a]
    by_cases b : 1 - 1/12 ≤ q
    · rw [if_pos (h2.mpr b), if_pos b]
    · rw [if_neg (fun h => b (h2.mp h)), if_neg b]

theorem bitsN_zero' (n : ℕ) : bitsN n 0 = List.replicate n false := by
  simp [bitsN, List.ofFn_const]

theorem bitsN_inj' {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n) (h : bitsN n u = bitsN n v) :
    u = v := by
  rw [← numB_bitsN_of_lt n u hu, ← numB_bitsN_of_lt n v hv, h]

theorem prv_zero (S P : ConstrSOSP.Circuit)
    (hP0 : P.eval (List.replicate S.n false) = List.replicate S.n false) :
    (eolGraph S P).prv 0 = none := by
  show eolPrv S P 0 = none
  cases h : eolPrv S P 0 with
  | none => rfl
  | some u =>
    rw [eolPrv_eq_some] at h
    obtain ⟨hu, h0, hne, -, hP⟩ := h
    rw [bitsN_zero', hP0, ← bitsN_zero' S.n] at hP
    exact absurd (bitsN_inj' hu h0 hP.symm) hne

end ContiguousCake597.Approximate.HTGlue

open ContiguousCake597.Approximate.HD ContiguousCake597.Approximate.HTGlue in
theorem solution :
    CardinalMatching.SearchReduces QuasiStrictNE.EndOfLine (HZTractability.ThresholdDeg2 (1/12)) := by
  classical
  obtain ⟨nb, Λ, hnb, hΛ, hpos, hlen, hspec⟩ := lam_impl
  have hlen' : ∀ s x, x.length = nb s →
      (Λ (ContiguousCake597.Approximate.MEM.pairEnc s x)).length = nb s := fun s x hx => hlen s x hx
  obtain ⟨F, hF, hFs⟩ := ContiguousCake597.Approximate.MEM.eol_instance_tool Λ Λ hΛ hΛ nb hnb hpos
    hlen' hlen'
  obtain ⟨fM, hfM, hfMs⟩ := mat_impl_wf
  obtain ⟨g, hg, hgs⟩ := dec_impl F hF
  refine ⟨fM ∘ F, g, CookPvsNP.polyTimeComputable_comp F fM hF hfM, hg, ?_⟩
  rintro s ⟨S, P, hSW, hPW, hn, hn1, hP0, hS0, rfl⟩
  obtain ⟨CS, CP, hFeq, hCSW, -, hCSn, -, hev⟩ := hFs (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P)
  obtain ⟨hnbe, hlab⟩ := hspec S P hSW hPW hn hn1
  have hCn : CS.n = (IF S P).N * 8 := hCSn.trans hnbe
  have hN1 : 1 ≤ (IF S P).N := by
    have := hpos (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P); omega
  have hdiv : CS.n / 8 = (IF S P).N := by omega
  have hwf := pcNet_wf CS hCSW (CS.n / 8) 8 (by omega) (by norm_num) (by omega) (by omega)
  have hdeg := kcompile_deg (pcNet CS (CS.n / 8) 8) hwf.1 hwf.2
  have hfs : (fM ∘ F) (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) =
      CardinalMatching.encRatMatrix (kcompile (pcNet CS (CS.n / 8) 8)).n
        (thrMat (kcompile (pcNet CS (CS.n / 8) 8))) := by
    simp only [Function.comp_apply, hFeq, hfMs _ _ hCSW]
  refine ⟨⟨_, _, hdeg.1, fun u v => by unfold thrMat; split <;> simp,
    by rw [graph_thrMat]; exact hdeg.2, hfs⟩, ?_⟩
  rintro t ⟨n', A', -, -, -, hfs', z, rfl, hz⟩
  rw [hfs] at hfs'
  obtain ⟨e, hA⟩ := ContiguousCake597.Approximate.HTInj.encRatMatrix_inj _ _ _ _ hfs'
  subst e
  obtain rfl : A' = thrMat (kcompile (pcNet CS (CS.n / 8) 8)) := hA
  replace hz := thr_transfer _ _ _ hz
  have hgz := hgs S P CS CP hSW hPW hn hn1 hFeq hCn z
  refine ⟨S, P, hSW, hPW, hn, hn1, hP0, hS0, rfl, ?_⟩
  change QuasiStrictNE.EOLSolution S P (g (pairEnc _ _))
  rw [hgz]

  set x : ℕ → Option Bool := fun j => decQ (1/12) (z (kidx (pcNet CS (CS.n / 8) 8) j)) with hx_def
  have hks : KSat (pcNet CS (CS.n / 8) 8) x := by
    have := kcompile_sound (((1/12 : ℚ) : ℝ)) (by norm_num) (by norm_num) (pcNet CS (CS.n / 8) 8) hwf.1
      (fun v => (z v : ℝ)) hz
    intro k hk
    have h := this k hk
    simp only [dec_decQ] at h
    exact h
  set G := eolGraph S P with hG_def
  have hval := baseCol_valid G
  have hB : (IF S P).Boundary := foldAll_boundary _ (plSS_boundary _ hval)
  have hIN : (IF S P).N = CS.n / 8 := hdiv.symm
  have hlam : ∀ bs : List Bool, bs.length = CS.n / 8 * 8 → ∀ i : Fin (CS.n / 8),
      (CS.eval bs).getD i.val false =
        (IF S P).lab (fun j => unaryDec (CS.n / 8) 8 bs (Fin.cast hIN j)) (Fin.cast hIN.symm i) := by
    intro bs hbs i
    have hbs' : bs.length = nb (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) := by
      rw [hnbe, ← hdiv]; exact hbs
    rw [(hev bs hbs').1]
    have := hlab bs (by rw [← hdiv]; exact hbs) (Fin.cast hIN.symm i)
    simp only [Fin.val_cast] at this
    rw [show ContiguousCake597.Approximate.MEM.pairEnc = pairEnc from rfl, this]
    congr 1
  obtain ⟨X, hX, hXk⟩ := pcNet_sound CS hCSW (CS.n / 8) 8 (by omega) (by norm_num) (by omega)
    (by omega) (IF S P) hIN (fun i => foldAll_w _ (plSS_boundary _ hval) i) hlam hB x hks
  have hX2 := foldAll_sound _ (plSS_boundary _ hval) X hX
  obtain ⟨y, hy, hpan⟩ := plSS_sound _ hval _ hX2
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
  obtain ⟨k, hk, rfl⟩ := hXk y0 hy0
  have hpt : (fun j => pcPoint (CS.n / 8) 8 x k (Fin.cast hIN j)) = pcPoint (IF S P).N 8 x k := by
    funext j
    simp only [pcPoint, Fin.val_cast, hdiv]
  rw [hpt] at hpan
  have hV : 0 < G.V := Nat.two_pow_pos _
  have hend := baseCol_sound G hV (prv_zero S P hP0) _ hpan
  have hsolk : QuasiStrictNE.EOLSolution S P (bitsN S.n (candW S P (pcNet CS (CS.n / 8) 8) z k)) :=
    eolGraph_end S P hSW hPW hn hS0 _ hend
  have hkK : k < 3 * (IF S P).N * 8 * 8 := by rw [← hdiv]; exact hk
  unfold decOut
  cases hf : (List.range (3 * (IF S P).N * 8 * 8)).find?
      (fun k => decide (QuasiStrictNE.EOLSolution S P (bitsN S.n (candW S P (pcNet CS (CS.n / 8) 8) z k)))) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf k (List.mem_range.mpr hkK)
    simp only [decide_eq_true_eq] at this
    exact this hsolk
  | some k' =>
    have := List.find?_some hf
    simpa using this
