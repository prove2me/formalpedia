-- Prove2me | solution 1 for GlobalTheory.exists_generic_comp_orbit_eq_comp_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:51.003252+00:00
-- url     : https://prove2.me/submissions/c98a0572-a027-489c-b5d3-b933fb7b0e0a

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_70.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExists
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Theorems.hex_cc.hex_11.Thm_GlobalTheory_rowPermGL_mul_apply
import Theorems.hex_53.hex_99.Thm_GlobalTheory_leading_minor_univGL_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d5.hex_89.Thm_GlobalTheory_FlagZ_flagPt_eq_comp_cell
import Theorems.hex_b3.hex_79.Thm_GlobalTheory_FlagZ_flagPt_univGL
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_f4.hex_eb.Thm_GlobalTheory_exists_blockLower_mul_blockUpper
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι)
    (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)) :
    ∃ s : Sp (FractionRing (GLRing ι N)) ⟶ Sp (CellRing a l),
      spMap (algebraMap (GLRing ι N) (FractionRing (GLRing ι N))) ≫ orbit a l = s ≫ cell a l w := by
  set K := FractionRing (GLRing ι N)
  set φ := algebraMap (GLRing ι N) K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have h (τ : ι) := exists_blockLower_mul_blockUpper K N {s | ∃ k, a k = τ ∧ (l k : ℕ) = s}
    (GeneralLinearGroup.map φ (rowPermGL _ (w τ).symm * univGL ι N τ)) fun k hk => by
      refine Ne.isUnit fun h => leading_minor_univGL_ne_zero (w τ) τ k hk (hφ ?_)
      rw [map_zero, RingHom.map_det]
      exact h
  choose L b hLb hL hb using h
  have hB (τ : ι) (i j : Fin N) : Below a l τ i j ↔
      ∃ s ∈ {s | ∃ k, a k = τ ∧ (l k : ℕ) = s}, (j : ℕ) < s ∧ s ≤ (i : ℕ) :=
    ⟨fun ⟨k, h₁, h₂⟩ => ⟨_, ⟨k, h₁, rfl⟩, h₂⟩, fun ⟨_, ⟨k, h₁, h₂⟩, h₃⟩ => ⟨k, h₁, h₂ ▸ h₃⟩⟩
  refine ⟨_, Eq.trans ?_ (flagPt_eq_comp_cell a l w (fun τ => rowPermGL K (w τ) * L τ) b
    (fun τ i j hij => by rw [rowPermGL_mul_apply]; exact hL τ _ _ (mt (hB _ _ _).2 hij))
    fun τ i j hij => hb τ i j ((hB _ _ _).1 hij))⟩
  rw [← flagPt_univGL, spMap_flagPt]
  congr 1
  funext τ
  rw [Pi.mul_apply, mul_assoc, ← hLb]
  ext i j
  rw [rowPermGL_mul_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, rowPermGL_mul_apply,
    Equiv.symm_apply_apply]
end GlobalTheory
