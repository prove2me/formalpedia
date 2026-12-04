-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.rs_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:21.169753+00:00
-- url     : https://prove2.me/submissions/427d81d9-f35c-4028-be18-2f8960a72e51

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution (π : CuspSub E a) (γ : Eˣ) {ψ : Sm E a} (hψ : ψ ∈ π.V) : rs a (diagUnits E γ) ψ = ψ :=
  Subtype.ext <| funext fun g => by
    have e : GeneralLinearGroup.scalar (Fin a) (diagUnits E γ) = ratGL E a (GeneralLinearGroup.scalar (Fin a) γ) :=
      (map_scalar _ γ).symm
    rw [rt_apply, ← scalar_comm, e, (π.cusp ψ hψ).1.left]
end GlobalTheory.CuspRep.Central
