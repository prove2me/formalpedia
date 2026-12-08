-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.exists_mem_grpH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:36:36.812367+00:00
-- url     : https://prove2.me/submissions/a3c05ec7-bb25-4643-8466-9cb047027a78

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_69.hex_7a.Thm_GlobalTheory_HeckeSplitAll_norm_le_one_of_sub_le
import Theorems.hex_38.hex_57.Thm_GlobalTheory_HeckeSplitAll_cut_val
import Theorems.hex_f6.hex_48.Thm_GlobalTheory_HeckeSplitAll_cut_inv
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_HeckeSplitAll_cut_mul
import Theorems.hex_2b.hex_c6.Thm_GlobalTheory_HeckeSplitAll_cut_pt
import Theorems.hex_b1.hex_05.Thm_GlobalTheory_HeckeSplitAll_mem_grpH_of_good
import Theorems.hex_c9.hex_50.Thm_GlobalTheory_HeckeSplitAll_epInf_sq
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_22.hex_15.Thm_Formalism_IndefR_Fin_U1_incA_eq_pt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ab.hex_ae.Thm_GlobalTheory_HeckeSplitAll_Approx_norm_nat_le_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {D : D7}
namespace GlobalTheory.HeckeSplitAll
theorem _root_.solution (N : ℕ) (hN : N ≠ 0) (δ : 𝓞 D.host.E) (Δ : 𝓞 D.host.F)
    (hδ : D.sp.cm.sig (δ : D.host.E) = -δ) (hδ0 : (δ : D.host.E) ≠ 0)
    (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ) (α β : D.host.F) (hn : α * α - Δ * (β * β) ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 D.host.F))) (hg : ∀ v ∉ T, GoodAt N (Δ : D.host.F) α β v)
    (hT : ∀ v ∈ T, ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) (epv v)) :
    ∃ g ∈ grpH D N,
      (g : AE D) = pt (δ : D.host.E) (pairA D.host.F (algebraMap _ _ α) 1) (pairA D.host.F (algebraMap _ _ β) 0) ∧
      ((g⁻¹ : (AE D)ˣ) : AE D) =
        pt (δ : D.host.E) (pairA D.host.F (algebraMap _ _ (α / (α * α - Δ * (β * β)))) 1)
          (pairA D.host.F (algebraMap _ _ (-β / (α * α - Δ * (β * β)))) 0) := by
  set n : D.host.F := α * α - Δ * (β * β) with hndef
  have hyy : (algebraMap D.host.F D.host.E α + algebraMap D.host.F D.host.E β * δ) *
      (algebraMap D.host.F D.host.E (α / n) + algebraMap D.host.F D.host.E (-β / n) * δ) = 1 := by
    have h0 : algebraMap D.host.F D.host.E n ≠ 0 := (map_ne_zero _).2 hn
    have h1 : algebraMap D.host.F D.host.E n = algebraMap D.host.F D.host.E α * algebraMap D.host.F D.host.E α -
        δ * δ * (algebraMap D.host.F D.host.E β * algebraMap D.host.F D.host.E β) := by
      rw [hndef, map_sub, map_mul, map_mul, map_mul, hΔ]
    rw [map_div₀, map_div₀, map_neg]
    field_simp
    rw [h1]; ring
  let y : D.host.Eˣ := ⟨_, _, hyy, by rw [mul_comm]; exact hyy⟩
  let Y : (AE D)ˣ := Units.map (incA D).toMonoidHom y
  have hY : Y ∈ grpH D N := Subgroup.subset_closure (Or.inl (Or.inl ⟨y, rfl⟩))
  have hY1 : (Y : AE D) = pt (δ : D.host.E) (algebraMap _ _ α) (algebraMap _ _ β) := incA_eq_pt _ α β
  have hY2 : ((Y⁻¹ : (AE D)ˣ) : AE D) = pt (δ : D.host.E) (algebraMap _ _ (α / n)) (algebraMap _ _ (-β / n)) :=
    incA_eq_pt _ _ _
  have e1 : ∀ c : D.host.F, epInf D.host.F * algebraMap _ _ c + (1 - epInf D.host.F) =
      pairA D.host.F (algebraMap _ _ c) 1 := fun c => by
    refine Prod.ext ?_ ?_
    · show 1 * algebraMap D.host.F (Ainf D.host.F) c + (1 - 1) = algebraMap D.host.F (Ainf D.host.F) c
      ring
    · show 0 * algebraMap D.host.F (Af D.host.F) c + (1 - 0) = 1
      ring
  have e2 : ∀ c : D.host.F, epInf D.host.F * algebraMap _ _ c = pairA D.host.F (algebraMap _ _ c) 0 := fun c => by
    refine Prod.ext ?_ ?_
    · show 1 * algebraMap D.host.F (Ainf D.host.F) c = algebraMap D.host.F (Ainf D.host.F) c
      ring
    · show 0 * algebraMap D.host.F (Af D.host.F) c = 0
      ring
  have e3 : ∀ (c : D.host.F) v, ((1 - epInf D.host.F) * algebraMap _ _ c + (1 - (1 - epInf D.host.F))).2 v =
      algebraMap D.host.F (v.adicCompletion D.host.F) c := fun c v => by
    show (1 - 0) * algebraMap D.host.F (v.adicCompletion D.host.F) c + (1 - (1 - 0)) = _
    ring
  have e4 : ∀ (c : D.host.F) v, ((1 - epInf D.host.F) * algebraMap _ _ c).2 v =
      algebraMap D.host.F (v.adicCompletion D.host.F) c := fun c v => by
    show (1 - 0) * algebraMap D.host.F (v.adicCompletion D.host.F) c = _
    ring
  have hx : cut (idem_compl (epInf_sq D.host.F)) Y ∈ grpH D N := by
    refine mem_grpH_of_good N hN δ T hT _ _ _ _ _ (by rw [cut_val, hY1, cut_pt]) (by rw [cut_inv, hY2, cut_pt])
      ?_ ?_ fun v hv => ?_
    · show (1 - 1) * algebraMap D.host.F (Ainf D.host.F) α + (1 - (1 - 1)) = 1
      ring
    · show (1 - 1) * algebraMap D.host.F (Ainf D.host.F) β = 0
      ring
    · obtain ⟨g1, g2, g3⟩ := hg v hv
      rw [e3, e4, e3, e4, map_div₀, map_div₀, norm_div, norm_div, g3, div_one, div_one, map_neg, norm_neg]
      exact ⟨g1, g2, norm_le_one_of_sub_le (g1.trans (norm_nat_le_one v N)), g2.trans (norm_nat_le_one v N)⟩
  refine ⟨cut (epInf_sq D.host.F) Y, ?_, by rw [cut_val, hY1, cut_pt, e1, e2], by rw [cut_inv, hY2, cut_pt, e1, e2]⟩
  rw [eq_mul_inv_of_mul_eq (cut_mul (epInf_sq D.host.F) Y)]
  exact mul_mem hY (inv_mem hx)
end GlobalTheory.HeckeSplitAll
