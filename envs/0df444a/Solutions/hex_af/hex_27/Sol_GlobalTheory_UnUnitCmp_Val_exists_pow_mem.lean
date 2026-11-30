-- Prove2me | solution 1 for GlobalTheory.UnUnitCmp.Val.exists_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:27:30.358147+00:00
-- url     : https://prove2.me/submissions/25884a38-a897-4fb0-ad0f-a340bf613021

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Theorems.hex_de.hex_31.Thm_GlobalTheory_UnUnitCmp_Val_finUnit_pow
import Theorems.hex_47.hex_96.Thm_GlobalTheory_UnUnitCmp_Val_exists_pow_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnUnitCmp GlobalTheory.UnUnitCmp.Val
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.UnUnitCmp.Val
theorem _root_.solution {I : Type} [Fintype I] (φ : I → L →+* ℂ) (K : Subfield ℂ) (h1 : ∀ i x, φ i x ∈ K)
    (h2 : ∀ i x, starRingEnd ℂ (φ i x) ∈ K) (χ : HChar L) (hχ : χ.IsUnitary) (n : I → ℤ) (hn : χ.HasInf φ n)
    (x : Ideles L) (hx : IsFinIdele x) : ∃ m : ℕ, 0 < m ∧ ((χ.1 x : ℂˣ) : ℂ) ^ m ∈ K := by
  obtain ⟨m, hm, hu⟩ := finUnit_pow χ hχ
  obtain ⟨h, hh, u, k, u1, u2, e⟩ := exists_pow_eq x hx
  have e1 := congrArg χ.1 e
  rw [map_mul, map_mul, map_pow, χ.2.2 k, mul_one, ← eq_mul_inv_iff_mul_eq] at e1
  have hK : ((χ.1 (infDiag k) : ℂˣ) : ℂ) ^ 2 ∈ K := by
    have : ((χ.1 (infDiag k) : ℂˣ) : ℂ) = _ := hn k
    rw [this, ← Finset.prod_pow]
    refine prod_mem fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, div_pow, ← Complex.mul_conj']
    exact zpow_mem (div_mem (pow_mem (h1 _ _) _) (mul_mem (h1 _ _) (h2 _ _))) _
  refine ⟨h * (m * 2), by positivity, ?_⟩
  rw [pow_mul, ← Units.val_pow_eq_pow_val (χ.1 x), e1, Units.val_mul, mul_pow, pow_mul, hu u u1 u2, one_pow, one_mul,
    Units.val_inv_eq_inv_val, inv_pow, mul_comm, pow_mul]
  exact inv_mem (pow_mem hK _)
end GlobalTheory.UnUnitCmp.Val
