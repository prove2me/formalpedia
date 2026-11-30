-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.mkW_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:47.000035+00:00
-- url     : https://prove2.me/submissions/0f26359f-0cba-49d0-986e-20c7d302475f

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_64.hex_14.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_eta_unit
import Theorems.hex_ce.hex_36.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_mkW_decompU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution {f₁ f₁' f₂ f₂' : Fin (r + 1) → V} {T T' : F}
    (hF₁ : Formalism.MainNotions.ThinScalesBound.FrameK H f₁ T) (hF₁' : Formalism.MainNotions.ThinScalesBound.FrameK H f₁' T')
    (hF₂ : Formalism.MainNotions.ThinScalesBound.FrameK H f₂ T) (hF₂' : Formalism.MainNotions.ThinScalesBound.FrameK H f₂' T')
    (hD₁ : IsUnit (H.Dl f₁ f₁' (r + 1))) (hD₂ : IsUnit (H.Dl f₂ f₂' (r + 1)))
    (hG₁ : IsUnit (H.Dl f₁ f₁' (r + 1) * M.L.cj (H.Dl f₁ f₁' (r + 1)) -
      algebraMap F E (T * T') * (H.Dl f₁ f₁' r * M.L.cj (H.Dl f₁ f₁' r))))
    (hG₂ : IsUnit (H.Dl f₂ f₂' (r + 1) * M.L.cj (H.Dl f₂ f₂' (r + 1)) -
      algebraMap F E (T * T') * (H.Dl f₂ f₂' r * M.L.cj (H.Dl f₂ f₂' r))))
    (hν : H.h (omP H f₁ f₁') (omP H f₁ f₁') = H.h (omP H f₂ f₂') (omP H f₂ f₂'))
    (φ : H.Wb f₁ ≃ₗ[E] H.Wb f₂)
    (hz : φ (H.mkW f₁ ⟨f₁ (Fin.last r), z_mem H f₁ T hF₁⟩) = H.mkW f₂ ⟨f₂ (Fin.last r), z_mem H f₂ T hF₂⟩)
    (ho : φ (H.mkW f₁ ⟨omP H f₁ f₁', omP_mem H f₁ f₁' hD₁⟩) = H.mkW f₂ ⟨omP H f₂ f₂', omP_mem H f₂ f₂' hD₂⟩)
    (u₁ : ↥(H.perp (H.X f₁))) (hu₁ : (u₁ : V) ∈ Submodule.span E (Set.range (Sum.elim f₁ f₁')))
    (u₂ : ↥(H.perp (H.X f₂))) (hu₂ : (u₂ : V) ∈ Submodule.span E (Set.range (Sum.elim f₂ f₂')))
    (c1 : H.h u₂ (f₂ (Fin.last r)) = H.h u₁ (f₁ (Fin.last r)))
    (c2 : H.h u₂ (omP H f₂ f₂') = H.h u₁ (omP H f₁ f₁')) :
    H.mkW f₂ u₂ = φ (H.mkW f₁ u₁) := by
  have e1 := eta_unit H f₁ f₁' T T' hF₁' hD₁ hG₁
  obtain ⟨α, hα₁⟩ : ∃ α : E, α * (1 + algebraMap F E T * H.h (omP H f₁ f₁') (omP H f₁ f₁')) =
      H.h u₁ (omP H f₁ f₁') - H.h (omP H f₁ f₁') (omP H f₁ f₁') * H.h u₁ (f₁ (Fin.last r)) :=
    ⟨(H.h u₁ (omP H f₁ f₁') - H.h (omP H f₁ f₁') (omP H f₁ f₁') * H.h u₁ (f₁ (Fin.last r))) *
      Ring.inverse (1 + algebraMap F E T * H.h (omP H f₁ f₁') (omP H f₁ f₁')),
      by rw [mul_assoc, Ring.inverse_mul_cancel _ e1, mul_one]⟩
  have hα₂ : α * (1 + algebraMap F E T * H.h (omP H f₂ f₂') (omP H f₂ f₂')) =
      H.h u₂ (omP H f₂ f₂') - H.h (omP H f₂ f₂') (omP H f₂ f₂') * H.h u₂ (f₂ (Fin.last r)) := by
    rw [← hν, c1, c2]
    exact hα₁
  rw [mkW_decompU H f₂ f₂' T T' hF₂ hF₂' hD₂ hG₂ u₂ hu₂ α hα₂, c1,
    mkW_decompU H f₁ f₁' T T' hF₁ hF₁' hD₁ hG₁ u₁ hu₁ α hα₁, map_add, map_smul, map_smul, hz, ho]
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
