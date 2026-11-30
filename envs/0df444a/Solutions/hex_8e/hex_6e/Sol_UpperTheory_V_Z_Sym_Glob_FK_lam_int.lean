-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.lam_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:30:42.553075+00:00
-- url     : https://prove2.me/submissions/07b2537e-7e25-4b72-931a-18b331fd76cc

import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_40.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKGlob
import Theorems.hex_d6.hex_b1.Thm_UpperTheory_V_Z_Sym_Glob_FK_lmap_re
import Theorems.hex_ed.hex_55.Thm_UpperTheory_V_Z_Sym_Glob_FK_lmap_im
import Theorems.hex_1d.hex_0f.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_glob
import Theorems.hex_70.hex_cd.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_cD
import Theorems.hex_24.hex_2a.Thm_UpperTheory_V_Z_Sym_Glob_FK_mem_RR
import Theorems.hex_95.hex_7b.Thm_UpperTheory_V_Z_Sym_Glob_FK_jj_apply
import Theorems.hex_27.hex_5f.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_im
import Theorems.hex_4e.hex_7e.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
variable (Δ)
variable {Δ}
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {c : ℕ} (hc : IsIntegral ℤ ((c : F) * Δ)) {y : Matrix (Fin 2) (Fin 2) (Lsq F Δ)} (h : y ∈ (RR Δ).comap (jj Δ)) (i j : Fin 2) :
    IsIntegral ℤ (2 * (y i j).re) ∧ IsIntegral ℤ (2 * c * Δ * (y i j).im) := by
  have h1 : ∀ v : Pl F, IsIntegral (Ov v) (lmap (cv v) Δ (y i j)) := fun v => by
    have h2 := (mem_RR.1 (Subring.mem_comap.1 h) v).2 i j
    rwa [jj_apply, Matrix.map_apply] at h2
  refine ⟨(int_glob _).2 fun v => ?_, (int_glob _).2 fun v => ?_⟩
  · have h2 := int_re _ (h1 v)
    rw [lmap_re] at h2
    rwa [map_mul, map_ofNat]
  · have h2 := int_im _ (int_cD hc v) (h1 v)
    rw [lmap_im] at h2
    rwa [map_mul, map_mul, map_mul, map_ofNat, map_natCast]
end UpperTheory.V.Z.Sym.Glob.FK
