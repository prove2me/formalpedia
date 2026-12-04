-- Prove2me | solution 1 for Formalism.L2.G.Cmp.dl_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:20:23.031047+00:00
-- url     : https://prove2.me/submissions/1d5afe6b-0876-4784-84f3-d8ce5d50833b

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Theorems.hex_3b.hex_76.Thm_Formalism_L2_G_Cmp_rowAct_map
import Theorems.hex_a5.hex_d1.Thm_Formalism_L2_G_Cmp_glMap_inv
import Theorems.hex_aa.hex_b9.Thm_Formalism_L2_G_Cmp_glMap_det
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_61.hex_b6.Thm_Formalism_GradedWeylDivisibility_ldlat_rowAct_inv_left
import Theorems.hex_1c.hex_06.Thm_Formalism_GradedWeylDivisibility_ldlat_rowAct_inv_right
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_cf.hex_5c.Thm_Formalism_L2_G_Cmp_dw_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
variable {O Kf LL : Type} [CommRing O] [Field Kf] [Algebra O Kf] [Field LL] (e : LL →+* Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (g : GL (Fin (m + 1)) LL) :
    Dl0 O m lam (colSpan O ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) ≤
      Submodule.span O {F | F ∈ Dl0 O m lam (colSpan O ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) ∧
        ∃ Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) LL, map e Q = F} := by
  set gK : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf := (g : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e with hgK
  have hdet : IsUnit gK.det := glMap_det e g
  rw [dw_eq hinj m lam hlam gK hdet]
  let T : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O →ₗ[O] MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf :=
    ((LinearMap.lsmul Kf _ (gK.det ^ (-(lam (Fin.last m))))).restrictScalars O) ∘ₗ
      ((rowAct Kf (n := m + 1) gK⁻¹).toLinearMap.restrictScalars O) ∘ₗ
        (mapAlgHom (Algebra.ofId O Kf)).toLinearMap
  have hT : ∀ x, T x = gK.det ^ (-(lam (Fin.last m))) • rowAct Kf gK⁻¹ (map (algebraMap O Kf) x) := fun x => rfl
  have hmem : ∀ f ∈ weyl O (m + 1) (m + 1) le_rfl (nuOf lam), T f ∈ deltaLTw O Kf m lam gK := by
    intro f hf
    refine ⟨rowAct Kf gK⁻¹ (map (algebraMap O Kf) f), ⟨f, hf, ?_⟩, rfl⟩
    change map (algebraMap O Kf) f = rowAct Kf gK (rowAct Kf gK⁻¹ (map (algebraMap O Kf) f))
    rw [ldlat_rowAct_inv_left rowActMul gK hdet]
  have key : weyl O (m + 1) (m + 1) le_rfl (nuOf lam) ≤
      (Submodule.span O {F | F ∈ deltaLTw O Kf m lam gK ∧
        ∃ Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) LL, map e Q = F}).comap T := by
    unfold weyl
    rw [Submodule.span_le]
    rintro _ ⟨wd, rfl⟩
    apply Submodule.subset_span
    refine ⟨hmem _ (Submodule.subset_span ⟨wd, rfl⟩), ?_⟩
    refine ⟨C ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det ^ (-(lam (Fin.last m)))) *
      rowAct LL ((g⁻¹ : GL (Fin (m + 1)) LL) : Matrix (Fin (m + 1)) (Fin (m + 1)) LL)
        (applyWord LL wd (hw LL le_rfl (nuOf lam))), ?_⟩
    rw [hT, map_mul, map_C, ← rowAct_map, ← lclosedeq_applyWord_map, lclosedeq_hw_map, ← lclosedeq_applyWord_map,
      lclosedeq_hw_map, ← glMap_inv, map_zpow₀, ← smul_eq_C_mul]
    congr 2
    rw [RingHom.map_det]; rfl
  rintro _ ⟨F0, ⟨f, hf, hfe⟩, rfl⟩
  have hfe' : map (algebraMap O Kf) f = rowAct Kf gK F0 := hfe
  have hF0 : F0 = rowAct Kf gK⁻¹ (map (algebraMap O Kf) f) := by
    rw [hfe', ldlat_rowAct_inv_right rowActMul gK hdet]
  have := key hf
  rw [Submodule.mem_comap, hT, ← hF0] at this
  exact this
end Formalism.L2.G.Cmp
