-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Level.transfer_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:24.335152+00:00
-- url     : https://prove2.me/submissions/51aabdfd-69a8-4598-b20c-f28c0634cf06

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_59.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelCore
import Definitions.hex_fc.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCore
import Definitions.hex_d7.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdTraceCore
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Level
theorem _root_.solution {R : Type} [CommRing R] (ψ : X.B.I.E →+* R) (ι : (Fin X.B.I.n → X.B.I.E) →+ (Fin X.B.I.n → R))
    (hιs : ∀ (c : X.B.I.E) x, ι (c • x) = ψ c • ι x) (T : Set (Fin D.R.rS)) (s : Fin X.B.I.n → X.B.I.E)
    (hs : s ∈ Submodule.span X.B.I.E (X.eR '' T)) :
    ι s ∈ Submodule.span R ((fun a => ι (X.eR a)) '' T) := by
  let ι' : (Fin X.B.I.n → X.B.I.E) →ₛₗ[ψ] (Fin X.B.I.n → R) :=
    { toFun := ι, map_add' := map_add ι, map_smul' := hιs }
  have hle : Submodule.span X.B.I.E (X.eR '' T) ≤
      (Submodule.span R ((fun a => ι (X.eR a)) '' T)).comap ι' := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  exact Submodule.mem_comap.mp (hle hs)
end Formalism.L2.SG.Pf.Level
