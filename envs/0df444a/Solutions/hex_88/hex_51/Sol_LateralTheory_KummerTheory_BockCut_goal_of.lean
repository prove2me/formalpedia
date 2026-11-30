-- Prove2me | solution 1 for LateralTheory.KummerTheory.BockCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:27.145046+00:00
-- url     : https://prove2.me/submissions/432fafdc-fa05-49cd-ab92-ed84f1eb9f86

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
import Definitions.hex_bb.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapOnClasses
import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_ca.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
import Definitions.hex_ae.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Theorems.hex_7f.hex_52.Thm_LateralTheory_KummerTheory_BockCut_post_comp
import Theorems.hex_5f.hex_5f.Thm_LateralTheory_KummerTheory_BockCut_post_nsmul
import Theorems.hex_f3.hex_ef.Thm_LateralTheory_KummerTheory_BockCut_red_comp
import Theorems.hex_31.hex_ca.Thm_LateralTheory_KummerTheory_BockCut_exact_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.BockCut
theorem _root_.solution (hD : DerDict) (hL : NatLES) (hX : RedEx) (hE : TwExt) (hEpi : RedEpi) (hS : TwSES) (hR : RedPost)
    (hP : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities) : LateralTheory.KummerTheory.Bock := by
  intro _ h8 _ _ l _ b E i _
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hnz : ∀ c : ℕ, NeZero (l ^ c) := fun c => ⟨pow_ne_zero _ hl⟩
  choose π hπ using fun (c a : ℕ) (h : a ≤ c) => hX (l ^ c) (l ^ a) (pow_dvd_pow l h) i
  have hc : ∀ (c a r : ℕ) (h1 : a ≤ c) (h2 : r ≤ a), π c a h1 ≫ π a r h2 = π c r (h2.trans h1) := fun c a r h1 h2 =>
    red_comp hP hE (pow_dvd_pow l h1) (pow_dvd_pow l h2) (hπ _ _ _) (hπ _ _ _) (hπ _ _ _)
  choose ι hι w hw using fun a : ℕ => hS l b a i (π (b + a) a (by omega)) (π (b + a) b (by omega)) (hπ _ _ _) (hπ _ _ _)
  have hsq : ∀ a : ℕ, π (a + 1) a (by omega) ≫ ι a = ι (a + 1) ≫ π (b + (a + 1)) (b + a) (by omega) := fun a => by
    have := hEpi l (b + (a + 1)) (a + 1) (by omega) i _ (hπ _ _ (Nat.le_add_left _ _))
    rw [← cancel_epi (π (b + (a + 1)) (a + 1) (Nat.le_add_left _ _)), ← Category.assoc, ← Category.assoc, hι, hc,
      ← hc (b + (a + 1)) (b + a) a (Nat.le_succ _) (Nat.le_add_left a b), Category.assoc, hι, Preadditive.comp_nsmul,
      Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
  obtain ⟨d, hd, hnat⟩ := hL ℤ ((chains ℤ).obj E)
  let e : ∀ (c : ℕ) (n : ℤ), Ht (l ^ c) E n i ≃+ HK ℤ ((chains ℤ).obj E) (TZ (l ^ c) i) n := fun c n =>
    AddEquiv.ofBijective (restrH (Int.castRingHom (ZMod (l ^ c))) E (tw (l ^ c) i) n) (h8 ℤ _ _ E _ n)
  have he : ∀ (c a : ℕ) (h : a ≤ c) (n : ℤ) (x : Ht (l ^ c) E n i),
      e a n (red (l ^ c) (l ^ a) E n i x) = HK.post ℤ _ (π c a h) n (e c n x) := fun c a h n x =>
    hR _ _ (pow_dvd_pow l h) i _ (hπ c a h) E n x
  let u : ∀ (a : ℕ) (n : ℤ), Ht (l ^ a) E n i →+ Ht (l ^ (b + a)) E n i := fun a n =>
    ((e (b + a) n).symm.toAddMonoidHom.comp (HK.post ℤ _ (ι a) n)).comp (e a n).toAddMonoidHom
  let δ : ∀ (a : ℕ) (n : ℤ), Ht (l ^ b) E n i →+ Ht (l ^ a) E (n + 1) i := fun a n =>
    ((e a (n + 1)).symm.toAddMonoidHom.comp (d _ (hw a) n)).comp (e b n).toAddMonoidHom
  have hu : ∀ a n x, e (b + a) n (u a n x) = HK.post ℤ _ (ι a) n (e a n x) := fun a n x => (e (b + a) n).apply_symm_apply _
  have hδ : ∀ a n x, e a (n + 1) (δ a n x) = d _ (hw a) n (e b n x) := fun a n x => (e a (n + 1)).apply_symm_apply _
  refine ⟨u, δ, fun a n => ⟨?_, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact exact_tr _ _ _ (hu a n) (he _ _ (by omega) n) (hd _ (hw a) n).1
  · exact exact_tr _ _ _ (he _ _ (by omega) n) (hδ a n) (hd _ (hw a) n).2.1
  · exact exact_tr _ _ _ (hδ a n) (hu a (n + 1)) (hd _ (hw a) n).2.2
  · apply (e (b + a) n).injective
    rw [hu, he _ _ (by omega), ← post_comp hD, hι, post_nsmul hD, map_nsmul]
  · apply (e a (n + 1)).injective
    let φ : ShortComplex.mk _ _ (w (a + 1)) ⟶ ShortComplex.mk _ _ (w a) :=
      { τ₁ := π (a + 1) a (by omega)
        τ₂ := π (b + (a + 1)) (b + a) (by omega)
        τ₃ := 𝟙 _
        comm₁₂ := hsq a
        comm₂₃ := (hc _ _ _ _ _).trans (Category.comp_id _).symm }
    have h1 := hnat _ _ (hw (a + 1)) (hw a) φ n (e b n x)
    have h2 := post_nsmul hD ((chains ℤ).obj E) 1 n (e b n x)
    rw [one_smul, one_smul] at h2
    rw [he _ _ (by omega), hδ, hδ]
    exact h1.trans (congrArg _ h2)
  · apply (e (b + a) n).injective
    rw [he _ _ (by omega), hu, hu, he _ _ (by omega), ← post_comp hD, ← post_comp hD, hsq]
end LateralTheory.KummerTheory.BockCut
