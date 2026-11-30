-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.comap_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:02:49.35167+00:00
-- url     : https://prove2.me/submissions/e645100a-5057-4976-813b-23992377e3cc

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
import Theorems.hex_19.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_mem_swp
import Theorems.hex_24.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_map_fst_swp
import Theorems.hex_c8.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_swp_stable
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_spanOver_swap
import Theorems.hex_34.hex_58.Thm_GlobalTheory_T_locally_free_base_change_quotient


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
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  [IsScalarTower o Ω C] (R : Subalgebra o Ω) (RC : Subalgebra o C)
  (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC)
  {V Vc : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Vc] [Module C Vc] [Module Ω Vc]
  [IsScalarTower Ω C Vc]
  {Z Zc : Type} [AddCommGroup Z] [Module Ω Z] [AddCommGroup Zc] [Module C Zc] [Module Ω Zc]
  [IsScalarTower Ω C Zc]
  (b : V →ₗ[Ω] Vc) (b' : Z →ₗ[Ω] Zc)
include hR
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
theorem _root_.solution (hb : IsBaseChange C b) (hb' : IsBaseChange C b')
    (Γ : AddSubgroup (V × Z)) (N : ℕ) (hs : ∀ a ∈ R, ∀ v ∈ Γ, a • v ∈ Γ)
    (hf : LocFree R N (Γ.map (AddMonoidHom.snd V Z))) :
    (spanOver RC (Prod.map b b' '' Γ)).comap (AddMonoidHom.inl Vc Zc) =
      spanOver RC (b '' Γ.comap (AddMonoidHom.inl V Z)) := by
  have key := (GlobalTheory.T.locally_free_base_change_quotient R RC hR b' b hb' hb (swp Γ) ⊥ N (swp_stable R hs)
    (by rw [map_fst_swp]; exact hf) bot_le
    (by
      intro a _ v hv
      rw [AddSubgroup.mem_bot] at hv ⊢
      rw [hv, smul_zero])).2
  have hcom : (swp Γ).comap (AddMonoidHom.inr Z V) = Γ.comap (AddMonoidHom.inl V Z) := by
    ext x
    simp only [AddSubgroup.mem_comap, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply]
    exact mem_swp
  rw [hcom, spanOver_swap RC b' b Γ] at key
  rw [← key]
  ext x
  simp only [AddSubgroup.mem_comap, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply]
  exact (mem_swp (Γ := spanOver RC (Prod.map b b' '' Γ))).symm
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
