-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.idemSum_mul_fI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:11:31.230287+00:00
-- url     : https://prove2.me/submissions/63d7d701-63de-485c-8a27-700cd29c223f

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Theorems.hex_2a.hex_d8.Thm_Formalism_IndefR_Fin_PDB_splitIdem_mul_fI
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {e : AE D} {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P) :
    e * fI D = e ∧ cA D e * fI D = cA D e := by
  obtain ⟨⟨es, hes, rfl⟩, -⟩ := he
  have h1 : (∑ PP ∈ P, es PP) * fI D = ∑ PP ∈ P, es PP := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun PP hPP => splitIdem_mul_fI (hes PP hPP).1
  refine ⟨h1, ?_⟩
  have hc : cA D (fI D) = fI D := by
    show cA D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1)) = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    show (Algebra.TensorProduct.map (AlgHom.id D.host.F (AF D.host.F)) D.sp.cm.sig)
      (pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
  calc cA D (∑ PP ∈ P, es PP) * fI D = cA D (∑ PP ∈ P, es PP) * cA D (fI D) := by rw [hc]
    _ = cA D ((∑ PP ∈ P, es PP) * fI D) := (map_mul _ _ _).symm
    _ = _ := by rw [h1]
end Formalism.IndefR.Fin.PDB
