-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:12:54.075135+00:00
-- url     : https://prove2.me/submissions/1c66c911-bb3b-4df1-8a43-2a729f6945ef

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
import Theorems.hex_88.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_comap_inl
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_inf_top_prod
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Num_SpanExact_map_spanOver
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
  {A Ac : Type} [AddCommGroup A] [Module Ω A] [AddCommGroup Ac] [Module C Ac] [Module Ω Ac]
  [IsScalarTower Ω C Ac]
  {B Bc : Type} [AddCommGroup B] [Module Ω B] [AddCommGroup Bc] [Module C Bc] [Module Ω Bc]
  [IsScalarTower Ω C Bc]
  {S Sc : Type} [AddCommGroup S] [Module Ω S] [AddCommGroup Sc] [Module C Sc] [Module Ω Sc]
  [IsScalarTower Ω C Sc]
  (a : A →ₗ[Ω] Ac) (b : B →ₗ[Ω] Bc) (c : S →ₗ[Ω] Sc)
include hR
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
theorem _root_.solution (ha : IsBaseChange C a) (hb : IsBaseChange C b) (hc : IsBaseChange C c)
    (Gam : AddSubgroup (A × B)) (Del : AddSubgroup (B × S)) (hh : AddSubgroup B) (n₁ n₂ n₃ : ℕ)
    (hGs : ∀ x ∈ R, ∀ v ∈ Gam, x • v ∈ Gam) (hDs : ∀ x ∈ R, ∀ v ∈ Del, x • v ∈ Del)
    (hhs : ∀ x ∈ R, ∀ v ∈ hh, x • v ∈ hh)
    (f₁ : LocFree R n₁ (Del.map (AddMonoidHom.fst B S)))
    (hle : hh ≤ Del.map (AddMonoidHom.fst B S))
    (f₂ : LocFree R n₂ ((Del ⊓ hh.prod (⊤ : AddSubgroup S) : AddSubgroup (B × S)).map
      (AddMonoidHom.snd B S)))
    (f₃ : LocFree R n₂ (Del.map (AddMonoidHom.snd B S)))
    (f₄ : LocFree R n₃ (Gam.map (AddMonoidHom.snd A B)))
    (hGD : Gam.map (AddMonoidHom.snd A B) = Del.comap (AddMonoidHom.inl B S)) :
    (spanOver RC (Prod.map a b '' Gam) ⊓
        (⊤ : AddSubgroup Ac).prod (spanOver RC (b '' hh))).map (AddMonoidHom.fst Ac Bc) =
      spanOver RC (a '' (Gam ⊓ (⊤ : AddSubgroup A).prod hh : AddSubgroup (A × B)).map
        (AddMonoidHom.fst A B)) := by
  set T : AddSubgroup (B × S) := Del ⊓ hh.prod (⊤ : AddSubgroup S) with hT
  set K : AddSubgroup B := T.comap (AddMonoidHom.inl B S) with hK
  have hTs : ∀ x ∈ R, ∀ v ∈ T, x • v ∈ T := by
    rintro x hx ⟨u, v⟩ h
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 h
    refine AddSubgroup.mem_inf.2 ⟨hDs x hx _ h1, ?_⟩
    exact AddSubgroup.mem_prod.2 ⟨hhs x hx _ (AddSubgroup.mem_prod.1 h2).1, AddSubgroup.mem_top _⟩
  have hKs : ∀ x ∈ R, ∀ v ∈ K, x • v ∈ K := by
    intro x hx v hv
    have := hTs x hx _ hv
    simpa [hK] using this
  have hKhh : K ≤ hh := fun v hv => (AddSubgroup.mem_prod.1 (AddSubgroup.mem_inf.1 hv).2).1
  have hKG : K ≤ Gam.map (AddMonoidHom.snd A B) := by
    rw [hGD]
    exact fun v hv => (AddSubgroup.mem_inf.1 hv).1
  have e1 := (GlobalTheory.T.locally_free_base_change_quotient R RC hR b c hb hc Del hh n₁ hDs f₁ hle hhs).1
  have e2 := comap_inl R RC hR b c hb hc T n₂ hTs f₂
  have e3 := comap_inl R RC hR b c hb hc Del n₂ hDs f₃
  have e4 : (spanOver RC (Prod.map a b '' Gam)).map (AddMonoidHom.snd Ac Bc) =
      spanOver RC (b '' Gam.map (AddMonoidHom.snd A B)) := by
    have := SpanExact.map_spanOver RC (Prod.map a b '' (Gam : Set (A × B))) (LinearMap.snd C Ac Bc)
    refine Eq.trans this ?_
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, rfl⟩
      exact ⟨v, ⟨(u, v), h, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, rfl⟩
      exact ⟨_, ⟨(u, v), h, rfl⟩, rfl⟩
  have e5 := inf_top_prod R RC hR a b ha hb Gam K n₃ hGs f₄ hKG hKs
  have hspan : spanOver RC (b '' K) ≤ spanOver RC (b '' hh) := by
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨x, hx, e, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨x, hx, _, ⟨v, hKhh hv, rfl⟩, rfl⟩
  have e6 : spanOver RC (Prod.map a b '' Gam) ⊓
      (⊤ : AddSubgroup Ac).prod (spanOver RC (b '' hh)) =
      spanOver RC (Prod.map a b '' Gam) ⊓ (⊤ : AddSubgroup Ac).prod (spanOver RC (b '' K)) := by
    ext ⟨x, y⟩
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, hspan h2⟩⟩
    have h3 : y ∈ (spanOver RC (Prod.map a b '' Gam)).map (AddMonoidHom.snd Ac Bc) :=
      ⟨(x, y), h1, rfl⟩
    rw [e4, hGD, ← e3] at h3
    have h4 : (y, (0 : Sc)) ∈ spanOver RC (Prod.map b c '' Del) ⊓
        (spanOver RC (b '' hh)).prod (⊤ : AddSubgroup Sc) :=
      AddSubgroup.mem_inf.2 ⟨h3, AddSubgroup.mem_prod.2 ⟨h2, AddSubgroup.mem_top _⟩⟩
    rw [e1] at h4
    rw [← e2]
    exact h4
  have e7 : (Gam ⊓ (⊤ : AddSubgroup A).prod K : AddSubgroup (A × B)) =
      Gam ⊓ (⊤ : AddSubgroup A).prod hh := by
    ext ⟨x, y⟩
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, hKhh h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
    have h3 : y ∈ Gam.map (AddMonoidHom.snd A B) := ⟨(x, y), h1, rfl⟩
    rw [hGD] at h3
    exact AddSubgroup.mem_inf.2 ⟨h3, AddSubgroup.mem_prod.2 ⟨h2, AddSubgroup.mem_top _⟩⟩
  rw [e6, e5, e7]
  have := SpanExact.map_spanOver RC
    (Prod.map a b '' ((Gam ⊓ (⊤ : AddSubgroup A).prod hh : AddSubgroup (A × B)) : Set (A × B)))
    (LinearMap.fst C Ac Bc)
  refine Eq.trans this ?_
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, rfl⟩
    exact ⟨u, ⟨(u, v), h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, rfl⟩
    exact ⟨_, ⟨(u, v), h, rfl⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
