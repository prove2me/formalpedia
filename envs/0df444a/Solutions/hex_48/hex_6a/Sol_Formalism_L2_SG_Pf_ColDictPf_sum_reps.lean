-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ColDictPf.sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:51.223078+00:00
-- url     : https://prove2.me/submissions/908f1e8d-11fe-4c44-9073-b4a064e06c06

import Mathlib
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValC
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf
import Theorems.hex_17.hex_85.Thm_Formalism_L2_SG_Pf_ColDictPf_reps_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace TensorProduct ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.ColDict
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ColDictPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter)
namespace Formalism.L2.SG.Pf.ColDictPf
theorem _root_.solution {ι ι' : Type} [Fintype ι] [Fintype ι'] (s : ι → Hfin X u) (s' : ι' → Hfin X u)
    (K : Subgroup (Hfin X u))
    (hs : ∀ h, ∃! i, ∃ (γ : Gam X u) (κ : K), h = iotaF X u γ * s i * (κ : Hfin X u))
    (hs' : ∀ h, ∃! i, ∃ (γ : Gam X u) (κ : K), h = iotaF X u γ * s' i * (κ : Hfin X u))
    (Q : Hfin X u → ℂ) (hQ : ∀ (γ : Gam X u) (h : Hfin X u) (κ : K), Q (iotaF X u γ * h * (κ : Hfin X u)) = Q h) :
    ∑ i, Q (s i) = ∑ i', Q (s' i') := by
  obtain ⟨e, he⟩ := reps_equiv X u s s' K hs hs'
  calc ∑ i, Q (s i) = ∑ i, Q (s' (e i)) := Finset.sum_congr rfl fun i _ => by
          obtain ⟨γ, κ, h⟩ := he i
          rw [h, hQ]
    _ = ∑ i', Q (s' i') := Equiv.sum_comp e (fun i' => Q (s' i'))
end Formalism.L2.SG.Pf.ColDictPf
