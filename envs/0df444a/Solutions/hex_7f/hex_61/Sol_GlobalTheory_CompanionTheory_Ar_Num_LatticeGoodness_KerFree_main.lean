-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:01.948113+00:00
-- url     : https://prove2.me/submissions/f36cb591-91ea-4541-84be-85db1393f0e8

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_f1.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeKernelLocallyFree
import Theorems.hex_e1.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerFree_std_le_dual
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerFree_smul_mem_std
import Theorems.hex_25.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerFree_core
import Theorems.hex_56.hex_32.Thm_GlobalTheory_T_lattice_good_base_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → D.Good₂ R p χ → (∀ τ, mulLat w (stdLat R _) ≤ D.af R p (χ τ)) → ∀ τ, LocFree R (r τ) (D.kerH R p τ (χ τ)) := by
  intro o Ω _ _ _ F _ _ _ n Sg r s D R p w χ hC hB hG₁ hG₂ hw τ
  have hw0 : w ≠ 0 := by
    obtain ⟨c, -, hc⟩ := hC.2.2.1
    intro h
    apply hC.1
    rw [hc, h, mul_zero]
  obtain ⟨-, fH, hle, -⟩ := (GlobalTheory.T.lattice_good_base_change D R p w χ hC hB hG₁).1 τ
  obtain ⟨-, fW, -, fO⟩ := hB.free τ
  obtain ⟨g1, g2, g3⟩ := hB.gam τ
  obtain ⟨d1, -, d3, d4⟩ := hB.del τ
  exact core R (D.W τ) (D.omHT τ) (D.Gam τ) (D.Del τ) (D.hh R p (χ τ)) w hw0 fW fO fH
    (std_le_dual R hle) (fun v hv => smul_mem_std R (hw τ) hv) (hG₂.im τ)
    (fun x hx => (hB.stable τ x hx).1) (fun x hx => (hB.stable τ x hx).2.1) g1 g2 g3 d1 d3 d4
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree
