-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.exists_wData_of_logRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:39:53.189194+00:00
-- url     : https://prove2.me/submissions/2c9f7bb4-938c-4197-9972-75e049e6727c

import Definitions.hex_10.hex_e8.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsA
import Definitions.hex_12.hex_cc.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsB
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_9e.hex_31.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsD
import Definitions.hex_c9.hex_a1.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WCharts
import Theorems.hex_4e.hex_a1.Thm_ReciprocityTheory_AnForm_R_inter_reesCharts
import Theorems.hex_01.hex_c0.Thm_ReciprocityTheory_AnForm_R_chart_aff
import Theorems.hex_71.hex_5a.Thm_ReciprocityTheory_AnForm_R_cocycle_of_nonZeroDivisor
import Theorems.hex_af.hex_d0.Thm_ReciprocityTheory_AnForm_R_algebraMap_reesChart_eq
import Theorems.hex_77.hex_73.Thm_ReciprocityTheory_AnForm_R_algebraMap_reesChart_mem_nonZeroDivisors
import Theorems.hex_f2.hex_32.Thm_ReciprocityTheory_AnForm_R_fracR_self
import Theorems.hex_a7.hex_54.Thm_ReciprocityTheory_AnForm_R_isAffineOpen_of_iso
import Theorems.hex_bc.hex_a4.Thm_ReciprocityTheory_AnForm_R_isIso_morphismRestrict_of_le
import Theorems.hex_34.hex_ad.Thm_ReciprocityTheory_AnForm_R_res_mem_nonZeroDivisors
import Theorems.hex_cd.hex_e6.Thm_ReciprocityTheory_AnForm_R_sec_algebraMap_of_iso
import Theorems.hex_5c.hex_a4.Thm_ReciprocityTheory_AnForm_R_sec_mem_nonZeroDivisors
import Theorems.hex_01.hex_95.Thm_ReciprocityTheory_AnForm_R_sing_subset_projB
import Theorems.hex_eb.hex_25.Thm_ReciprocityTheory_AnForm_R_sncAt_of_not_mem
import Theorems.hex_ed.hex_81.Thm_ReciprocityTheory_AnForm_R_yC_yq
import Theorems.hex_38.hex_eb.Thm_ReciprocityTheory_AnForm_R_yC_yt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (hQ : FinalTheorems.FinTypeQE)
    {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hP : IsMultiHomogIdeal P) (hD : IsMultiHomogIdeal D)
    (hrad : P.IsRadical)
    (hsing : ∀ (p : (k : K) → ι k) (y : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval y h = 0) →
      ¬ IsRegularLocalRing (chartLocRing P p y) → ∀ f ∈ D, eval y f = 0)
    (hmin : ∀ q ∈ P.minimalPrimes, IsRelevant q → ¬ D ≤ q)
    (hL : FinalTheorems.LogResStC (projX P hP) (projB P D hP)) :
    Nonempty (WData P D hP) := by
  obtain ⟨J, W, π, h1, h2, h3, h4, -, ⟨U0, hU0, hiso0⟩, -, h8, h9⟩ := hL
  choose m g hg V hV e he using fun p => h9 (chartOpen hP p)
  choose I iso hiso hsec using fun p i => chart_aff hP p π (g p) i (V p i) (e p i) (he p i)
  have hle : ∀ p i, V p i ≤ π ⁻¹ᵁ (chartOpen hP p).1 := fun p i => (le_iSup (V p) i).trans (hV p).le
  let secH : ∀ p i, FinalTheorems.reesChart (g p) i →+* Γ(W, V p i) := fun p i =>
    ((V p i).topIso.hom.hom).comp (((e p i).hom.appTop).hom.comp
      (Scheme.ΓSpecIso (.of (FinalTheorems.reesChart (g p) i))).inv.hom)
  have hsa : ∀ p i r, secH p i (algebraMap _ (FinalTheorems.reesChart (g p) i) r) =
      π.appLE _ (V p i) (hle p i) r := fun p i r =>
    sec_algebraMap_of_iso π (chartOpen hP p) (V p i) (hle p i) _ (e p i) (he p i) r
  have hnz : ∀ p i, π.appLE _ (V p i) (hle p i) (g p i) ∈ nonZeroDivisors Γ(W, V p i) := fun p i =>
    (hsa p i (g p i)) ▸ sec_mem_nonZeroDivisors _ _ (algebraMap_reesChart_mem_nonZeroDivisors _ _)
  have hgeq : ∀ p i k, π.appLE _ (V p i) (hle p i) (g p k) =
      (V p i).topIso.hom ((e p i).hom.appTop ((Scheme.ΓSpecIso _).inv (fracR (g p) i k))) *
        π.appLE _ (V p i) (hle p i) (g p i) := by
    intro p i k
    calc π.appLE _ (V p i) (hle p i) (g p k)
        = secH p i (algebraMap _ (FinalTheorems.reesChart (g p) i) (g p k)) := (hsa p i (g p k)).symm
      _ = secH p i (fracR (g p) i k * algebraMap _ (FinalTheorems.reesChart (g p) i) (g p i)) :=
          congrArg (secH p i) (algebraMap_reesChart_eq (g p) i k)
      _ = secH p i (fracR (g p) i k) * secH p i (algebraMap _ (FinalTheorems.reesChart (g p) i) (g p i)) :=
          map_mul (secH p i) _ _
      _ = secH p i (fracR (g p) i k) * π.appLE _ (V p i) (hle p i) (g p i) :=
          congrArg (secH p i (fracR (g p) i k) * ·) (hsa p i (g p i))
  have hinter : ∀ p i j, V p i ⊓ V p j = W.basicOpen ((V p i).topIso.hom ((e p i).hom.appTop
      ((Scheme.ΓSpecIso _).inv (fracR (g p) i j)))) := fun p i j =>
    inter_reesCharts π J h2 (chartOpen hP p) (g p) (hg p) (V p) (hle p) (e p) (he p) i j _ rfl
  have eq1 : ∀ p {O Q : W.Opens} (hQ : Q ≤ π ⁻¹ᵁ (chartOpen hP p).1) (h : O ≤ Q) r,
      W.presheaf.map (homOfLE h).op (π.appLE _ Q hQ r) = π.appLE _ O (h.trans hQ) r := by
    intro p O Q hQ h r
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  refine ⟨{
    W := W, π := π, lft := ?_, J := J, blowup := h2, support_le := h1, regular := h3, snc := h4,
    isIso_off := ?_, m := m, g := g, span_g := hg,
    pres := fun p i => AffPres.mk (V p i) _ (I p i) (iso p i) (hiso p i),
    le_pres := hle, iSup_pres := hV,
    t := fun p i k => (V p i).topIso.hom ((e p i).hom.appTop ((Scheme.ΓSpecIso _).inv (fracR (g p) i k))),
    t_self := ?_, g_eq := hgeq, inter := hinter, t_cocycle := ?_,
    yq := fun p i q => finSumFinEquiv (Sum.inl (Fintype.equivFin _ q)),
    yt := fun p i k => finSumFinEquiv (Sum.inr k),
    sec_yq := ?_, sec_yt := ?_, gen := ?_ }⟩
  · have := h8
    infer_instance
  · have := hiso0
    refine isIso_morphismRestrict_of_le (U := U0) π ?_
    intro x hx
    have hx' : x ∉ (projB P D hP : Set (projX P hP)) := hx
    have hreg : IsRegularLocalRing ((projX P hP).presheaf.stalk x) := by
      by_contra hn
      exact hx' (sing_subset_projB hP hD hQ hsing hn)
    show x ∈ (U0 : Set (projX P hP))
    rw [hU0]
    exact sncAt_of_not_mem (projB P D hP) x hx' hreg
  · intro p i
    dsimp only
    simp only [fracR_self, map_one]
  · intro p i j k
    dsimp only
    have hG := res_mem_nonZeroDivisors (inf_le_left : V p i ⊓ V p j ≤ V p i)
      (isAffineOpen_of_iso _ (e p i)) (hnz p i)
    exact cocycle_of_nonZeroDivisor
      (W.presheaf.map (homOfLE (inf_le_left : V p i ⊓ V p j ≤ V p i)).op).hom
      (W.presheaf.map (homOfLE (inf_le_right : V p i ⊓ V p j ≤ V p j)).op).hom
      (hgeq p i j) (hgeq p i k) (hgeq p j k)
      (eq1 p (hle p i) (inf_le_left : V p i ⊓ V p j ≤ V p i) (g p j))
      (eq1 p (hle p j) (inf_le_right : V p i ⊓ V p j ≤ V p j) (g p j))
      (eq1 p (hle p i) (inf_le_left : V p i ⊓ V p j ≤ V p i) (g p k))
      (eq1 p (hle p j) (inf_le_right : V p i ⊓ V p j ≤ V p j) (g p k)) hG
  · intro p i q
    dsimp only
    exact (hsec p i _).trans ((congrArg (fun a => (V p i).topIso.hom ((e p i).hom.appTop
      ((Scheme.ΓSpecIso (.of (FinalTheorems.reesChart (g p) i))).inv a))) (yC_yq hP p (g p) i q)).trans
        (hsa p i _))
  · intro p i k
    dsimp only
    exact (hsec p i _).trans (congrArg (fun a => (V p i).topIso.hom ((e p i).hom.appTop
      ((Scheme.ΓSpecIso (.of (FinalTheorems.reesChart (g p) i))).inv a))) (yC_yt hP p (g p) i k))
  · intro p i l
    dsimp only
    refine ⟨X l, ?_, by rw [sub_self]; exact zero_mem _⟩
    rw [vars_X]
    intro a ha
    rw [Finset.mem_singleton] at ha
    rw [ha]
    rcases h : finSumFinEquiv.symm l with q | k
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(Fintype.equivFin _).symm q, Finset.mem_univ _, ?_⟩
      simp only [Equiv.apply_symm_apply, ← h]
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_univ _, ?_⟩
      simp only [← h, Equiv.apply_symm_apply]
end ReciprocityTheory.AnForm.R
