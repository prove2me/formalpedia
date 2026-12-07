-- Prove2me | solution 1 for GlobalTheory.WachLattice.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:41.165456+00:00
-- url     : https://prove2.me/submissions/bbfe8654-aa50-4a25-b237-a0e620f3a459

import Mathlib
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfOneTmul
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticesExistAllLayersOfBhattScholze
import Theorems.hex_10.hex_9c.Thm_GlobalTheory_WachLattice_build_prism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fc.Thm_GlobalTheory_Fon_EE_inj
import Theorems.hex_55.hex_b1.Thm_GlobalTheory_Prism_locAinf_actWCbHom_eq
import Theorems.hex_5c.hex_99.Thm_GlobalTheory_T_exists_wach_prism_over_integers
import Theorems.hex_63.hex_15.Thm_GlobalTheory_T_exists_wittTilt_lattice_tensor_cancel
import Theorems.hex_40.hex_8a.Thm_GlobalTheory_T_wachInclusion_injective_saturated_inter
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_T_witt_twist_invariant_basis_change
import Theorems.hex_32.hex_f4.Thm_GlobalTheory_WachLattice_coord_tensor
import Theorems.hex_30.hex_3d.Thm_GlobalTheory_WachLattice_exists_basis_OL
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_WachLattice_isUnit_of_one_tmul
import Theorems.hex_59.hex_c5.Thm_P2M_GlobalTheory_WachLattice_res__eq_one_52be48511cc0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism
open GlobalTheory GlobalTheory.WachLattice
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.WachLattice
theorem _root_.solution : GlobalTheory.Published.BhattScholzeCrystallineLattices →
    ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → WachEx AI := by
  intro BS l _ P AI tied K s LL hG Γ R I hW E
  obtain ⟨PS, PW, ev, ioH, gH, a, z, π, Q, ha, hio, -, hγ, hioH, hev, hπ, -, hker, hI, hQ, hz, hloc, -, hS, hA⟩ :=
    GlobalTheory.T.exists_wach_prism_over_integers l P AI K s LL hG Γ R I hW
  obtain ⟨hinj, hunit, -, -⟩ := GlobalTheory.T.wachInclusion_injective_saturated_inter l P AI K s LL hG Γ R I hW
  obtain ⟨d, ⟨o⟩⟩ := exists_basis_OL LL
  have := LL.2
  have := Module.Free.of_basis o
  have := Module.Finite.of_basis o
  have : Nontrivial R.EE := R.EE_inj.nontrivial
  have : Nontrivial (RW LL) := hinj.nontrivial
  have hO : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  change Nonempty (WN E _)
  rw [← hz]
  refine build_prism BS E hO (P.PD_p K) ev ioH gH a z π Q
    (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] ↥(OL LL) ⊗[ℤ_[l]] WCb l).toRingHom
    (fun x => ?_) ha hinj hunit hγ hioH hev hπ hker hI hQ hloc hS o (hA d o) (coord_tensor o)
    (fun w => isUnit_of_one_tmul w) (fun w => ?_) (fun g w => ?_) (GlobalTheory.T.exists_wittTilt_lattice_tensor_cancel l K LL) (fun T hT => ?_)
    (fun g => P.χQ (g : GQ l) = 1) (fun g hg => resΓ_eq_one Γ hO g ?_)
    (GlobalTheory.T.witt_twist_invariant_basis_change l P AI K s LL hG Γ R I hW E)
  · rw [I.ioE_ext, hio]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  · exact Algebra.TensorProduct.map_tmul _ _ _ _
  · rw [← locAinf_actWCbHom_eq AI]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  · obtain ⟨C, j, h⟩ := (BS l K _ _ (isAinf_ainfObj K)).1 P AI ⟨tied⟩ LL T hT
    exact ⟨_, C, j, h, fun _ _ => rfl⟩
  · rw [P.PD_χ, hg, Units.val_one]
end GlobalTheory.WachLattice
