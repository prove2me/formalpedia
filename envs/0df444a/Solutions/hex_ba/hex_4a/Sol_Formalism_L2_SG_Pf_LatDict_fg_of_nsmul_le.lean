-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.fg_of_nsmul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:07:29.070103+00:00
-- url     : https://prove2.me/submissions/97f23bc3-9282-414c-9aa1-7324e13b949a

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution {P L : Submodule (𝓞 D.host.E) (VS D).V} (hL : L.FG) (N : ℕ) (hN : 0 < N)
    (h : ∀ y ∈ P, N • y ∈ L) : P.FG := by
  let f : (VS D).V →ₗ[𝓞 D.host.E] (VS D).V := N • LinearMap.id
  have hf : Function.Injective f := by
    intro a b hab
    have e : ((N : D.host.E)) • (a - b) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, smul_sub]
      exact sub_eq_zero.2 hab
    rcases smul_eq_zero.1 e with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.2 hN.ne')
    · exact sub_eq_zero.1 h0
  have hle : P.map f ≤ L := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have : IsNoetherian (𝓞 D.host.E) L := isNoetherian_of_fg_of_noetherian L hL
  have h1 : ((P.map f).comap L.subtype).FG := IsNoetherian.noetherian _
  have h2 : ((P.map f).comap L.subtype).map L.subtype = P.map f := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hle
  exact Submodule.fg_of_fg_map_injective f hf (h2 ▸ h1.map _)
end Formalism.L2.SG.Pf.LatDict
