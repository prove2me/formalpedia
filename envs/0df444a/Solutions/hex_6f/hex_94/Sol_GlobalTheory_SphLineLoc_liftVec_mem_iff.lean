-- Prove2me | solution 1 for GlobalTheory.SphLineLoc.liftVec_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:32:44.247127+00:00
-- url     : https://prove2.me/submissions/4ca8087c-5ff0-4b7f-951c-6cfd6982d32d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianColumnsLinearParametrisationFinitePlac
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer
import Theorems.hex_8c.hex_5f.Thm_GlobalTheory_SphLineLoc_mem_latHat_iff_comp
import Theorems.hex_d1.hex_b2.Thm_GlobalTheory_SphLineLoc_comp_of_idem
import Theorems.hex_63.hex_58.Thm_GlobalTheory_SphLineLoc_liftVec_idem
import Theorems.hex_8b.hex_b3.Thm_GlobalTheory_SphLineLoc_compFin_liftVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineLoc
open GlobalTheory.InertLagParam GlobalTheory.UnitaryInjAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.KBridge
variable {n : ℕ}
namespace GlobalTheory.SphLineLoc
theorem _root_.solution {W : Spc F E n} (hL : W.L.FG) (v : Pl F) (y : Fin n → Fv F v ⊗[F] E) :
    liftVec v y ∈ latHat W ↔ y ∈ latLoc F W.L v := by
  obtain ⟨h1, h2⟩ := comp_of_idem (liftVec_idem v y)
  rw [mem_latHat_iff_comp hL]
  constructor
  · rintro ⟨-, h⟩; have := h v; rwa [compFin_liftVec] at this
  · intro hy
    refine ⟨h1, fun u => ?_⟩
    by_cases hu : u = v
    · subst hu; rw [compFin_liftVec]; exact hy
    · rw [h2 u hu]; exact zero_mem _
end GlobalTheory.SphLineLoc
