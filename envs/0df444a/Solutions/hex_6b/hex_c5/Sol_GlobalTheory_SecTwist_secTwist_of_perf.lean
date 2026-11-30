-- Prove2me | solution 1 for GlobalTheory.SecTwist.secTwist_of_perf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:26.746964+00:00
-- url     : https://prove2.me/submissions/8aaa9a70-415f-4a45-9793-41ab31bd9e1c

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_e5.hex_47.Thm_GlobalTheory_SecTwist_perf_bas
import Theorems.hex_3c.hex_68.Thm_GlobalTheory_SecTwist_perf_lift
import Theorems.hex_b6.hex_ca.Thm_GlobalTheory_SecTwist_Bas_exists_unique
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_SecTwist_finrank_of_isSecBasis
import Theorems.hex_11.hex_c1.Thm_GlobalTheory_SecTwist_lbIso_refl
import Theorems.hex_da.hex_f4.Thm_GlobalTheory_SecTwist_geometric_fibre
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution : (∀ (R : Type) [CommRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)), Smooth f → IsProjBy f → ∀ M : LB X, M.IsLB → Nonempty (Perf f M)) → (∀ (S : Scheme.{0}) (P : PolAV S) (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ S) (X : Scheme.{0}) (π : X ⟶ P.A.left) (f : X ⟶ Spec (CommRingCat.of R)), IsPullback π f P.A.hom t → ∃ N : ℕ, 1 ≤ N ∧ ∃ (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw (P.L.pull π) N)), (pw (P.L.pull π) N).IsLB ∧ VeryAmpleBy f (pw (P.L.pull π) N) s) → (∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ), 1 ≤ n → FirstCohomologyVanishes (pw P.L n)) → (∀ (X X' : Scheme.{0}) (e : X' ⟶ X) (M : LB X) (M' : LB X'), IsIso e → M.IsLB → M'.IsLB → (∃ w : LB.Iso M' (M.pull e), w.IsGen) → FirstCohomologyVanishes M → FirstCohomologyVanishes M') → (∀ (R K : Type) [CommRing R] [Field K] (g₀ : R →+* K) (a b c : ℕ) (D₀ : Matrix (Fin b) (Fin a) R) (D₁ : Matrix (Fin c) (Fin b) R), D₁ * D₀ = 0 → (∀ w : Fin b → K, (D₁.map g₀).mulVec w = 0 → ∃ v, (D₀.map g₀).mulVec v = w) → ∃ (r : R) (n : ℕ) (B : Matrix (Fin a) (Fin n) R), g₀ r ≠ 0 ∧ D₀ * B = 0 ∧ ∀ (R' : Type) [CommRing R'] (g : R →+* R'), IsUnit (g r) → ∀ v : Fin a → R', (D₀.map g).mulVec v = 0 → ∃! z : Fin n → R', (B.map g).mulVec z = v) → PolBaseChangeSt → (∀ (S : Scheme.{0}) (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (n : ℕ), 1 ≤ n → Module.finrank Γ((Over.mk t).left, ⊤) (SecM P.A P.L n (Over.mk t)) = n ^ P.g) → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (q : ℕ), 1 ≤ q → ∀ c : Over.mk t ⟶ P.A, ∃ d : Over.mk t ⟶ P.A, d ^ q = c ∧ ∃ w : LB.Gen (LB.LinComb P.L (K := Fin 3) ![(snd (Over.mk t) P.A).left, (translPt P.A c).left, (translPt P.A d).left] ![(q : ℤ) - 1, 1, -(q : ℤ)]), w.IsGen) → SecTwistSt := by
  intro hPerf hProj hVan hIso hMat hBC hH0 hTW S P q hq R _ _ t c
  let T : Over S := Over.mk t
  let f : (T ⊗ P.A).left ⟶ Spec (CommRingCat.of R) := (fst T P.A).left
  have pb : IsPullback (snd T P.A).left f P.A.hom t := (IsPullback.of_hasPullback T.hom P.A.hom).flip
  have hM : (twistLB P.A P.L q c).IsLB := LB.isLB_linComb P.isLB _ _
  have hsm : Smooth f := MorphismProperty.of_isPullback (P := @Smooth) pb P.isAb.smooth
  obtain ⟨N, -, m, s, hN, hs⟩ := hProj S P R t _ _ f pb
  obtain ⟨Q⟩ := hPerf R _ f hsm ⟨_, hN, m, s, hs⟩ _ hM
  let k := IsLocalRing.ResidueField R
  let K := AlgebraicClosure k
  let g₀ : R →+* K := (algebraMap k K).comp (IsLocalRing.residue R)
  obtain ⟨P', π, hdim, hπ, H⟩ := geometric_fibre hBC hTW P q hq c K (Spec.map (CommRingCat.ofHom g₀))
  have hL : (LPow P'.A P'.L q (baseOver _)).IsLB := LB.isLB_linComb P'.isLB _ _
  have hMπ := LB.isLB_pull hM π
  have h1 : FirstCohomologyVanishes ((twistLB P.A P.L q c).pull π) := by
    have : IsIso (snd (baseOver (Spec (CommRingCat.of K))) P'.A).left :=
      (IsPullback.of_hasPullback (𝟙 _) P'.A.hom).isIso_snd_of_isIso
    refine hIso _ _ (snd (baseOver _) P'.A).left _ _ this (isLB_pw P'.isLB q) hMπ ?_ (hVan K P' q hq)
    exact H.symm.trans hMπ hL (LB.isLB_pull (isLB_pw P'.isLB q) _)
      ((lbIso_refl (isLB_pw P'.isLB q)).chartPull (chartPullPw _ _ _) (chartPullPull _ _ _ rfl))
  obtain ⟨r, n, B, hr, hB, hu⟩ := hMat R K g₀ _ _ _ Q.D₀ Q.D₁ Q.comp (Q.exact K g₀ _ π _ hπ h1)
  have hru : IsUnit r := by
    by_contra h
    exact hr (by
      show algebraMap k K (IsLocalRing.residue R r) = 0
      rw [(IsLocalRing.residue_eq_zero_iff r).2 h, map_zero])
  have hn : n = q ^ P.g := by
    obtain ⟨b, hb⟩ := perf_bas Q g₀ hπ B hB (hu K g₀ (hru.map _))
    obtain ⟨b', hb'⟩ := hb.of_iso hMπ hL H.symm
    haveI : Nontrivial Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
    rw [← finrank_of_isSecBasis P'.A P'.L q _ b' hb'.exists_unique, ← hdim]
    exact hH0 _ P' K (𝟙 _) q hq
  subst hn
  refine ⟨?_, fun sbar => ?_⟩
  · have h₀ : IsPullback (𝟙 _) f f (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
      rw [CommRingCat.ofHom_id, Spec.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    obtain ⟨b, hb⟩ := perf_bas Q (RingHom.id R) h₀ B hB (hu R _ hru)
    obtain ⟨b', hb'⟩ := hb.of_iso (LB.isLB_pull hM _) hM
      ((lbIso_refl hM).chartPull (chartPullPull _ _ _ rfl) (chartPullId _))
    exact ⟨b', hb'.exists_unique⟩
  · let ρ : Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ t) ⟶ T :=
      Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) rfl
    have hρ : IsPullback (ρ ▷ P.A).left (fst _ P.A).left f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := by
      refine IsPullback.of_right ?_ (congrArg (fun q => q.left) (whiskerRight_fst ρ P.A)) pb
      exact (congrArg (fun a => IsPullback a _ P.A.hom _)
        (congrArg (fun q => q.left) (whiskerRight_snd ρ P.A))).mpr (IsPullback.of_hasPullback _ P.A.hom).flip
    exact perf_lift P.L _ _ Q _ IsLocalRing.residue_surjective hρ B hB (hu _ _ (hru.map _)) sbar
end GlobalTheory.SecTwist
