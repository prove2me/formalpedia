-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.nsmul_pairA_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:27:37.699821+00:00
-- url     : https://prove2.me/submissions/405c4062-bcc0-493c-b79a-bc8c481c03ca

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution (m M : ℕ) (β : Af D.host.F) (z : D.host.E) :
    (m * M) • (pairA D.host.F 0 β ⊗ₜ[D.host.F] z) =
      pairA D.host.F 0 ((m : Af D.host.F) * β) ⊗ₜ[D.host.F] ((M : D.host.E) * z) := by
  calc (m * M) • (pairA D.host.F 0 β ⊗ₜ[D.host.F] z) = m • (M • (pairA D.host.F 0 β ⊗ₜ[D.host.F] z)) := by
        rw [mul_smul]
    _ = (m • pairA D.host.F 0 β) ⊗ₜ[D.host.F] (M • z) := by
        rw [← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = _ := by
        congr 1
        · exact Prod.ext (by show (m • (0 : Ainf D.host.F)) = 0; rw [smul_zero])
            (by show m • β = (m : Af D.host.F) * β; rw [nsmul_eq_mul])
        · rw [nsmul_eq_mul]
end Formalism.IndefR.Fin.PDB
