-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:58.363863+00:00
-- url     : https://prove2.me/submissions/bcecac5f-52d4-47de-bde0-0035011e2f9f

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
import Theorems.hex_51.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_core
import Theorems.hex_e7.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_smul_mem_stdLat_of_mem_hh
import Theorems.hex_60.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_GraphRestrict_main
import Theorems.hex_67.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodBaseChange_main
import Theorems.hex_27.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_isBaseChange_bcMap
import Theorems.hex_90.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_locFree_divLat
import Theorems.hex_21.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_locFree_stdLat
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
open GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → D.Good₂ R p χ → (∀ τ, mulLat w (stdLat R _) ≤ D.af R p (χ τ)) → ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ τ, (D.bc RC).kerH RC p τ (fun a => algebraMap Ω C (χ τ a)) = spanOver RC (bcMap Ω C _ '' D.kerH R p τ (χ τ)) := by
  intro o Ω _ _ _ F _ _ _ n Sg r s D R p w χ hcd hB hG₁ hG₂ hw C _ _ _ _ RC hR τ
  obtain ⟨h1a, h1b⟩ := GlobalTheory.T.lattice_good_base_change D R p w χ hcd hB hG₁
  have hhh := (h1b C RC hR).2 τ |>.2.1
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨hp, -, ⟨c, -, hc⟩, -⟩ := hcd
    exact hp (by simpa using hc)
  have hhfree : LocFree R n (D.hh R p (χ τ)) := (h1a τ).2.1
  obtain ⟨hdF, hdS, hd0, hdG⟩ := hB.del τ
  obtain ⟨-, -, -, hOm⟩ := hB.free τ
  have hGs := (fun x hx => (hB.stable τ x hx).1)
  have hDs := (fun x hx => (hB.stable τ x hx).2.1)
  have eF : (D.Del τ).map (AddMonoidHom.fst _ _) = divLat w (stdLat R (Fin n)) := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact (hdF x).1 ⟨y, h⟩
    · intro hv
      obtain ⟨y, hy⟩ := (hdF v).2 hv
      exact ⟨(v, y), hy, rfl⟩
  have eS : (D.Del τ).map (AddMonoidHom.snd _ _) = divLat w (D.omHT τ) := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact (hdS y).1 ⟨x, h⟩
    · intro hv
      obtain ⟨y, hy⟩ := (hdS v).2 hv
      exact ⟨(y, v), hy, rfl⟩
  have hGD : (D.Gam τ).map (AddMonoidHom.snd _ _) = (D.Del τ).comap (AddMonoidHom.inl _ _) := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact (hdG y).2 ⟨x, h⟩
    · intro hv
      obtain ⟨y, hy⟩ := (hdG v).1 hv
      exact ⟨(y, v), hy, rfl⟩
  have hG2 : LocFree R n ((D.Gam τ).map (AddMonoidHom.snd _ _)) := by
    rw [hGD]
    refine (LocFreeSchanuel.main R n (s τ) (divLat w (stdLat R (Fin n))) (divLat w (D.omHT τ)) (D.omHT τ)
      (D.Del τ) (LatticeGoodness.locFree_divLat R hw0 (LatticeGoodness.locFree_stdLat R n))
      (LatticeGoodness.locFree_divLat R hw0 hOm) hOm hDs ?_ ?_ hd0 ?_).2
    · intro v y h
      exact ⟨(hdF v).1 ⟨y, h⟩, (hdS y).1 ⟨v, h⟩⟩
    · exact fun v hv => (hdF v).2 hv
    · exact fun y hy => (hdS y).2 hy
  have hle : D.hh R p (χ τ) ≤ (D.Del τ).map (AddMonoidHom.fst _ _) := by
    rw [eF]
    exact fun v hv => smul_mem_stdLat_of_mem_hh D R p w (χ τ) (hw τ) hv
  have key := core R RC hR (bcMap Ω C (Fin (r τ))) (bcMap Ω C (Fin n)) (bcMap Ω C (Fin (s τ)))
    (LatticeGoodness.isBaseChange_bcMap Ω C _) (LatticeGoodness.isBaseChange_bcMap Ω C _)
    (LatticeGoodness.isBaseChange_bcMap Ω C _) (D.Gam τ) (D.Del τ) (D.hh R p (χ τ)) n (s τ) n hGs hDs hhfree.1
    (by rw [eF]; exact LatticeGoodness.locFree_divLat R hw0 (LatticeGoodness.locFree_stdLat R n)) hle (hG₂.im τ)
    (by rw [eS]; exact LatticeGoodness.locFree_divLat R hw0 hOm) hG2 hGD
  unfold LieLatticeData.kerH
  rw [hhh]
  exact key
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
