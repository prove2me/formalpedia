-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.dg_mem_Kc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:21.930087+00:00
-- url     : https://prove2.me/submissions/405cc023-d4e3-4b5b-85b4-af80d83acdfb

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_d8.hex_74.Thm_UpperTheory_V_Hi_GlAx_Kc_le
import Theorems.hex_e4.hex_8c.Thm_UpperTheory_V_Hi_GlAx_bd_zero
import Theorems.hex_5c.hex_57.Thm_UpperTheory_V_Hi_GlAx_mem_KO
import Theorems.hex_04.hex_70.Thm_UpperTheory_V_Hi_GlAx_mem_Kc
import Theorems.hex_2c.hex_c4.Thm_UpperTheory_V_Z_Sym_Sig_dg_mem_KO
import Theorems.hex_f6.hex_8f.Thm_UpperTheory_V_Z_Sym_Sig_mem_Kc_of
import Theorems.hex_61.hex_2e.Thm_UpperTheory_V_Z_Sym_Sig_mem_Uc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Z.Sym.Sig
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem portHelper903b71ce06ec (c : ℕ) : Uc k c ≤ Uo k := by
  rintro _ ⟨u, -, rfl⟩
  exact (Valuation.integer.integers (valuation k)).one_of_isUnit u.isUnit
end UpperTheory.V.Z.Sym.Sig
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem solution {c : ℕ} {s : Fin n → kˣ} : dg s ∈ Kc k n c ↔ ∀ i, s i ∈ Uc k c := by
  constructor
  · intro h i
    have a := (GlAx.mem_Kc.1 h).1 i i
    have b := GlAx.bd_zero.1 (GlAx.mem_KO.1 (GlAx.Kc_le c h)).1 i i
    have b' := GlAx.bd_zero.1 (GlAx.mem_KO.1 (GlAx.Kc_le c h)).2 i i
    rw [dg, ← map_inv] at b'
    simp only [dg, Matrix.sub_apply, val_diagT, diagonal_apply_eq, one_apply_eq] at a b b'
    refine mem_Uc.2 ⟨le_antisymm b ?_, a⟩
    have b2 : valuation k ((s i : k)⁻¹) ≤ 1 := by rw [← Units.val_inv_eq_inv_val]; exact b'
    rw [map_inv₀] at b2
    exact (inv_le_one₀ (zero_lt_iff.2 (by simp))).1 b2
  · intro h
    refine mem_Kc_of (dg_mem_KO fun i => UpperTheory.V.Z.Sym.Sig.portHelper903b71ce06ec k c (h i)) fun i j => ?_
    rw [dg, Matrix.sub_apply, val_diagT, diagonal_apply, one_apply]
    split_ifs
    exacts [(mem_Uc.1 (h i)).2, by simp]
