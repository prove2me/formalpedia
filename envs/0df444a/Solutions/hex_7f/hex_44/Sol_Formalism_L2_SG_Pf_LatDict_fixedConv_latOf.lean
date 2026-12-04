-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.fixedConv_latOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:46.334633+00:00
-- url     : https://prove2.me/submissions/50465256-6f4c-4b78-96ac-f6365a7c57f0

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_c4.hex_54.Thm_Formalism_L2_SG_Pf_LatDict_mem_latOf_split
import Theorems.hex_b4.hex_21.Thm_Formalism_L2_SG_Pf_LatDict_prV_Xs
import Theorems.hex_2f.hex_eb.Thm_Formalism_L2_SG_Pf_LatDict_prV_zu
import Theorems.hex_7b.hex_2d.Thm_Formalism_L2_SG_Pf_LatDict_line_mem_iff
import Theorems.hex_08.hex_03.Thm_Formalism_L2_SG_Pf_LatDict_Xsp_eq
import Theorems.hex_e0.hex_46.Thm_Formalism_L2_SG_Pf_LatDict_xlam_latOf
import Theorems.hex_94.hex_5c.Thm_Formalism_L2_SG_Pf_LatDict_base_lattice_fixed_convex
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
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution (h : Hfin X u) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : (Λ : Set (VS D).V) = latOf X u h) : IsFixedConv Λ (gS D) (lf D (X.Fu u)) := by
  have hmemΛ : ∀ y, y ∈ Λ ↔ y ∈ latOf X u h := fun y => by rw [← SetLike.mem_coe, hΛ]
  have hc0 := base_lattice_fixed_convex X u
  refine ⟨fun P => ?_, fun c hc => ?_⟩
  · obtain ⟨c, h1, h2, h3⟩ := hc0.1 P
    exact ⟨c, h1, h2, by rw [xlam_latOf X u h Λ hΛ]; exact h3⟩
  · have hz : (lf D (X.Fu u)).fl.z = X.zu u := X.flagZVector u
    rw [hz] at hc
    obtain ⟨hsup, horth⟩ := Submodule.mem_inf.1 hc
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hsup
    have haΛ : a ∈ latOf X u h := (hmemΛ a).1 (Submodule.mem_inf.1 ha).1
    have hbX : b ∈ Xs X := by
      have := hb
      rw [Submodule.restrictScalars_mem, Xsp_eq] at this
      exact this
    have hcz : c • X.zu u ∈ latOf X u h := by
      have e : c • X.zu u = prV X a := by
        have h1 : prV X (c • X.zu u) = c • X.zu u := by rw [map_smul, prV_zu]
        rw [← h1, ← hab, map_add, prV_Xs X hbX, add_zero]
      rw [e]
      exact ((mem_latOf_split X u h a).1 haΛ).2
    have hL0 := (line_mem_iff X u h c).1 hcz
    refine hc0.2 c ?_
    rw [hz]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hL0, horth⟩), horth⟩
end Formalism.L2.SG.Pf.LatDict
