-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.latOf_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:08.0759+00:00
-- url     : https://prove2.me/submissions/499f63d6-f4e4-4fef-850e-cc7c37c920e4

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_ca.hex_1b.Thm_Formalism_L2_SG_Pf_LatDict_mem_latOf
import Theorems.hex_0a.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_mem_base_lattice_of_adelic
import Theorems.hex_42.hex_32.Thm_Formalism_L2_SG_Pf_LatDict_adelic_mem_of_base_lattice
import Theorems.hex_d7.hex_16.Thm_Formalism_L2_SG_Pf_LatDict_hmem_nsmul
import Theorems.hex_72.hex_60.Thm_Formalism_L2_SG_Pf_LatDict_incl_crd_nsmul
import Theorems.hex_ba.hex_4a.Thm_Formalism_L2_SG_Pf_LatDict_fg_of_nsmul_le
import Theorems.hex_8b.hex_7e.Thm_Formalism_DoubleCosetMeasures_P_mem_latOf
import Theorems.hex_71.hex_6f.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_mul_inv
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bd.hex_00.Thm_PIW_AdelClassFin_DictGen_exists_denominator_fmat
import Theorems.hex_6c.hex_10.Thm_PIW_AdelClassFin_DictGen_fmat_mul_inv
import Theorems.hex_6a.hex_e8.Thm_PIW_AdelClassFin_lattice_denominator
import Theorems.hex_5e.hex_ec.Thm_PI_WAU_B_fmat_mul_inv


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
theorem _root_.solution (h : Hfin X u) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : (Λ : Set (VS D).V) = latOf X u h) :
    Submodule.IsLattice D.host.E Λ := by
  obtain ⟨N, hN, hNL⟩ := PIW.AdelClassFin.DictGen.exists_denominator_fmat X.B.I PIW.AdelClassFin.lattice_denominator ((h : X.B.I.Gf) * X.xu u)
  have hL0 := (VS D).standardTuple_isLattice
  have hmemΛ : ∀ y, y ∈ Λ ↔ y ∈ latOf X u h := fun y => by rw [← SetLike.mem_coe, hΛ]
  have h1 : ∀ y ∈ Λ, N • y ∈ (VS D).L0 := by
    intro y hy
    rw [hmemΛ, mem_latOf] at hy
    apply mem_base_lattice_of_adelic X
    rw [incl_crd_nsmul]
    have := (hNL _ hy).1
    rwa [mulVec_mulVec, fmat_mul_inv, one_mulVec] at this
  have h2 : ∀ y ∈ (VS D).L0, N • y ∈ Λ := by
    intro y hy
    rw [hmemΛ, mem_latOf, hmem_nsmul]
    exact (hNL _ (adelic_mem_of_base_lattice X hy)).2
  refine ⟨fg_of_nsmul_le hL0.fg N hN h1, ?_⟩
  rw [eq_top_iff, ← hL0.span_eq_top, Submodule.span_le]
  intro y hy
  have e : y = ((N : D.host.E))⁻¹ • (N • y) := by
    rw [← Nat.cast_smul_eq_nsmul D.host.E, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h2 y hy))
end Formalism.L2.SG.Pf.LatDict
