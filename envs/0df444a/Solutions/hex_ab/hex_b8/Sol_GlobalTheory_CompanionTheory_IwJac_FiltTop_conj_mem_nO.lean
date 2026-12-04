-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.FiltTop.conj_mem_nO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:00:26.883101+00:00
-- url     : https://prove2.me/submissions/044e9215-9ab3-464a-a157-b81df3daa408

import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
import Theorems.hex_d3.hex_f6.Thm_GlobalTheory_CompanionTheory_IwJac_FiltTop_conj_tor_apply
import Theorems.hex_aa.hex_74.Thm_GlobalTheory_CompanionTheory_IwJac_FiltTop_mem_nO_of
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.FiltTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.FiltTop
theorem _root_.solution {ϖ : kˣ} {y : Fin n → ℤ} {m : GL (Fin n) k} (hm : m ∈ unipB k (Fin n))
    (h1 : ∀ i j, i < j →
      valuation k (((ϖ ^ (y i - y j) : kˣ) : k) * (m : Matrix (Fin n) (Fin n) k) i j) ≤ 1)
    (h2 : ∀ i j, i < j →
      valuation k (((ϖ ^ (y i - y j) : kˣ) : k) * ((m⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j) ≤ 1) :
    MulAut.conj (tor ϖ y) m ∈ nO k n := by
  have hu : ∀ m' ∈ unipB k (Fin n), (∀ i j, i < j →
      valuation k (((ϖ ^ (y i - y j) : kˣ) : k) * (m' : Matrix (Fin n) (Fin n) k) i j) ≤ 1) →
      MulAut.conj (tor ϖ y) m' ∈ unipB k (Fin n) ∧
        ∀ i j, valuation k (((MulAut.conj (tor ϖ y) m' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j) ≤ 1 := by
    intro m' hm' h
    obtain ⟨h0, hd⟩ := (mem_unipB k).1 hm'
    refine ⟨(mem_unipB k).2 ⟨fun i j hji => ?_, fun i => ?_⟩, fun i j => ?_⟩
    · rw [conj_tor_apply, h0 i j hji, mul_zero]
    · rw [conj_tor_apply, hd, sub_self, zpow_zero, Units.val_one, mul_one]
    · rw [conj_tor_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact h i j hij
      · rw [hd, sub_self, zpow_zero, Units.val_one, mul_one, map_one]
      · rw [h0 i j hij, mul_zero, map_zero]; exact zero_le'
  obtain ⟨a1, a2⟩ := hu m hm h1
  obtain ⟨_, b2⟩ := hu m⁻¹ (inv_mem hm) h2
  exact mem_nO_of a1 a2 (by rw [← map_inv]; exact b2)
end GlobalTheory.CompanionTheory.IwJac.FiltTop
