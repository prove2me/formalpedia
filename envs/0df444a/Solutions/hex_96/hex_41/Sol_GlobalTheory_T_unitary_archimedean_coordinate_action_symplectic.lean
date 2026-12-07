-- Prove2me | solution 1 for GlobalTheory.T.unitary_archimedean_coordinate_action_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:30.32009+00:00
-- url     : https://prove2.me/submissions/c37562ab-b1c7-4549-9ad9-0b196146ccee

import Mathlib
import Definitions.hex_a4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryArchimedeanCoordinateActionSymplectic
import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_bd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryArchimedeanCoordinateActionSymplecticStatement
import Theorems.hex_0b.hex_32.Thm_GlobalTheory_ArchLine_omega_archAct
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (h : UA σ W.J)
    (v v' : (Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)),
    omega (trP F (Fin n × Fin d)) (archAct M h v) (archAct M h v') = omega (trP F (Fin n × Fin d)) v v' := by
  first | exact @GlobalTheory.ArchLine.omega_archAct | exact GlobalTheory.ArchLine.omega_archAct | (intros; apply GlobalTheory.ArchLine.omega_archAct <;> assumption)
end _root_.GlobalTheory.T
