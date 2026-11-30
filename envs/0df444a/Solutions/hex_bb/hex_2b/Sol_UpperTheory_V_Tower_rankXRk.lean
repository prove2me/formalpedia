-- Prove2me | solution 1 for UpperTheory.V.Tower.rankXRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:56:16.420914+00:00
-- url     : https://prove2.me/submissions/37618020-f990-45c3-ac1f-4badea50896a

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_3c.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_LenOfCard
import Definitions.hex_38.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankXRk
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bf.hex_9c.Thm_UpperTheory_V_Kum_lenOfCard
import Theorems.hex_d0.hex_e7.Thm_UpperTheory_V_Kum_zmodToQZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
private theorem finite_simple (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[l] M]
    [h : IsSimpleModule ℤ_[l] M] : Finite M := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 h
  have := IsLocalRing.eq_maximalIdeal hI
  subst this
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  haveI : Finite (ℤ_[l] ⧸ IsLocalRing.maximalIdeal ℤ_[l]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := l)).toEquiv.symm
  exact Finite.of_equiv _ e.toEquiv.symm
private theorem finite_of_len (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[l] M]
    (h : IsFiniteLength ℤ_[l] M) : Finite M := by
  induction h with
  | of_subsingleton => infer_instance
  | @of_simple_quotient M _ _ N _ _ ih =>
    haveI : Finite (M ⧸ N.toAddSubgroup) := finite_simple l (M ⧸ N)
    haveI : Finite N.toAddSubgroup := ih
    exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := N.toAddSubgroup)).symm
private theorem len_le_iff (l : ℕ) [hl : Fact l.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[l] M] (r : ℕ) :
    Module.length ℤ_[l] M ≤ r ↔ Finite M ∧ Nat.card M ≤ l ^ r := by
  constructor
  · intro h
    haveI := finite_of_len l M (Module.length_ne_top_iff.1 (ne_top_of_le_ne_top (ENat.coe_ne_top r) h))
    obtain ⟨k, hk, hc⟩ := lenOfCard l M
    rw [hk] at h
    exact ⟨inferInstance, hc ▸ Nat.pow_le_pow_right hl.out.pos (by exact_mod_cast h)⟩
  · rintro ⟨_, h⟩
    obtain ⟨k, hk, hc⟩ := lenOfCard l M
    rw [hc] at h
    rw [hk]
    exact_mod_cast (Nat.pow_le_pow_iff_right hl.out.one_lt).1 h
private theorem xdual_comp {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {R S A B : Type} [CommRing R] [CommRing S] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module S B] (ι : A →+ B) (hι : Function.Injective ι) (N : ℕ) (U : Subgroup (G F Ω)) (φ : U → A) :
    φ ∈ XDual N U R A ↔ (fun x => ι (φ x)) ∈ XDual N U S B := by
  have h0 : ∀ a, ι a = 0 ↔ a = 0 := fun a => map_eq_zero_iff ι hι
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.comp ι, fun a b => by simp only [h2, map_add], fun A u h => (h0 _).2 (h3 A u h),
      fun A hA u h => (h0 _).2 (h4 A hA u h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨IsLocallyConstant.desc φ ι h1 hι, fun a b => hι (by rw [map_add]; exact h2 a b),
      fun A u h => (h0 _).1 (h3 A u h), fun A hA u h => (h0 _).1 (h4 A hA u h)⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
namespace UpperTheory.V.Tower
theorem _root_.solution :
    ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (N : ℕ) (U : Subgroup (G k Ω)) (r : ℕ), xRank l N U ≤ r ↔ Two.XRk l N (cycU l U) r := by
  intro k Ω _ _ _ _ _ l _ N U r
  obtain ⟨ι, hι, hr⟩ : ∃ ι : ZMod l →+ QZ l, Function.Injective ι ∧ ∀ x, x ∈ Set.range ι ↔ (l : ℤ_[l]) • x = 0 := by
    obtain ⟨ι, hι, hr, -⟩ := zmodToQZ l 1
    have key : ∀ n, n = l → (∃ ι : ZMod n →+ QZ l, Function.Injective ι ∧ ∀ x, x ∈ Set.range ι ↔ (l : ℤ_[l]) • x = 0) →
        ∃ ι : ZMod l →+ QZ l, Function.Injective ι ∧ ∀ x, x ∈ Set.range ι ↔ (l : ℤ_[l]) • x = 0 := by
      rintro n rfl h
      exact h
    exact key _ (pow_one l) ⟨ι, hι, fun x => by rw [hr, pow_one]⟩
  let f : XDual N (cycU l U) (ZMod l) (ZMod l) → Submodule.torsionBy ℤ_[l] (Dinf l N U) (l : ℤ_[l]) := fun φ =>
    ⟨⟨fun x => ι (φ.1 x), (xdual_comp ι hι N _ φ.1).1 φ.2⟩,
      (Submodule.mem_torsionBy_iff _ _).2 (Subtype.ext (funext fun x => (hr _).1 ⟨_, rfl⟩))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (funext fun x => hι (congrFun (congrArg (fun z => z.1.1) h) x)), fun ψ => ?_⟩
    have hψ : ∀ x, ψ.1.1 x ∈ Set.range ι := fun x =>
      (hr _).2 (congrFun (congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).1 ψ.2)) x)
    choose φ hφ using hψ
    have h : (fun x => ι (φ x)) = ψ.1.1 := funext hφ
    exact ⟨⟨φ, (xdual_comp ι hι N _ φ).2 (h ▸ ψ.1.2)⟩, Subtype.ext (Subtype.ext h)⟩
  have e := Equiv.ofBijective f hf
  rw [xRank, len_le_iff, ← e.finite_iff, ← Nat.card_congr e]
  exact Iff.rfl
end UpperTheory.V.Tower
