-- Prove2me | solution 1 for P2M_GlobalTheory_AbLaw_surjective_eval_Hom_of_isPushout_0cd96e70c806
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:04:55.72715+00:00
-- url     : https://prove2.me/submissions/d0668019-7bbf-4006-a68f-61df8d2dc93d

import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_3e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubmoduleEqTopOfSupSmulOfIsNilpotent
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
theorem _root_.solution {A B C P : CommRingCat.{0}} {α : A ⟶ B} {β : A ⟶ C} {c' : B ⟶ P}
    {d' : C ⟶ P} (h : IsPushout α β c' d') (hβ : Function.Surjective β) (hJ : IsNilpotent (RingHom.ker β.hom))
    {σ : Type} (r : σ → B) (hr : Function.Surjective (MvPolynomial.eval₂Hom d'.hom fun j => c'.hom (r j))) :
    Function.Surjective (MvPolynomial.eval₂Hom α.hom r)  := by
  classical
  obtain ⟨n, hn⟩ := hJ
  set J : Ideal A := RingHom.ker β.hom with hJdef
  set I : Ideal B := Ideal.map α.hom J with hIdef
  have hmapk : ∀ k : ℕ, I ^ k = Ideal.map α.hom (J ^ k) := fun k => (Ideal.map_pow _ _ _).symm
  have hIn : I ^ n = ⊥ := by
    rw [hmapk, hn]
    simp
  have hcomm : c'.hom.comp α.hom = d'.hom.comp β.hom := by
    have := congrArg CommRingCat.Hom.hom h.w
    simpa using this
  have hker : ∀ x : B, c'.hom x = 0 → x ∈ I := by
    intro x hx
    obtain ⟨σ', hσ'⟩ := hβ.hasRightInverse
    have hk : RingHom.ker β.hom ≤ RingHom.ker ((Ideal.Quotient.mk I).comp α.hom) := by
      intro a ha
      show Ideal.Quotient.mk I (α.hom a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha
    let g : C →+* B ⧸ I := RingHom.liftOfRightInverse β.hom σ' hσ' ⟨(Ideal.Quotient.mk I).comp α.hom, hk⟩
    have hg : g.comp β.hom = (Ideal.Quotient.mk I).comp α.hom :=
      RingHom.liftOfRightInverse_comp β.hom σ' hσ' ⟨(Ideal.Quotient.mk I).comp α.hom, hk⟩
    have w : α ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = β ≫ CommRingCat.ofHom g := by
      apply CommRingCat.hom_ext
      exact hg.symm
    have h1 := congrArg (fun m => (CommRingCat.Hom.hom m) x) (h.inl_desc (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom g) w)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, hx, map_zero] at h1
    have h2 : Ideal.Quotient.mk I x = 0 := h1.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  let f := MvPolynomial.eval₂Hom α.hom r
  let S : Subring B := f.range
  have hαS : ∀ a : A, α.hom a ∈ S := fun a => ⟨MvPolynomial.C a, by simp [f]⟩
  have hbase : ∀ b : B, ∃ s ∈ S, b - s ∈ I := by
    intro b
    obtain ⟨q, hq⟩ := hr (c'.hom b)
    obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective β.hom hβ q
    refine ⟨f q', ⟨q', rfl⟩, hker _ ?_⟩
    have e1 : c'.hom (f q') = MvPolynomial.eval₂ (c'.hom.comp α.hom) (fun j => c'.hom (r j)) q' :=
      by
        show c'.hom (MvPolynomial.eval₂ α.hom r q') = _
        rw [MvPolynomial.hom_eval₂]
    have e2 : MvPolynomial.eval₂Hom d'.hom (fun j => c'.hom (r j)) (MvPolynomial.map β.hom q') =
        MvPolynomial.eval₂ (d'.hom.comp β.hom) (fun j => c'.hom (r j)) q' := by
      simpa using MvPolynomial.eval₂_map d'.hom (fun j => c'.hom (r j)) β.hom q'
    rw [map_sub, sub_eq_zero, e1, hcomm, ← e2]
    exact hq.symm
  have hstep : ∀ k : ℕ, ∀ x ∈ I ^ k, ∃ s ∈ S, x - s ∈ I ^ (k + 1) := by
    intro k x hx
    rw [hmapk] at hx
    have key : ∀ y : B, y ∈ Ideal.span (α.hom '' (J ^ k : Ideal A)) → ∀ b : B, ∃ s ∈ S, b * y - s ∈ I ^ (k + 1) := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ∀ b : B, ∃ s ∈ S, b * y - s ∈ I ^ (k + 1)) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, hj, rfl⟩ b
        obtain ⟨s, hs, hi⟩ := hbase b
        refine ⟨s * α.hom j, S.mul_mem hs (hαS j), ?_⟩
        have : b * α.hom j - s * α.hom j = (b - s) * α.hom j := by ring
        rw [this, pow_succ']
        exact Ideal.mul_mem_mul hi (by rw [hmapk]; exact Ideal.mem_map_of_mem _ hj)
      · intro b; exact ⟨0, S.zero_mem, by simp⟩
      · intro y z _ _ hy hz b
        obtain ⟨s1, hs1, h1⟩ := hy b
        obtain ⟨s2, hs2, h2⟩ := hz b
        refine ⟨s1 + s2, S.add_mem hs1 hs2, ?_⟩
        have : b * (y + z) - (s1 + s2) = (b * y - s1) + (b * z - s2) := by ring
        rw [this]
        exact add_mem h1 h2
      · intro c y _ hy b
        obtain ⟨s, hs, h1⟩ := hy (b * c)
        exact ⟨s, hs, by simpa [smul_eq_mul, _root_.mul_assoc] using h1⟩
    obtain ⟨s, hs, h1⟩ := key x hx 1
    exact ⟨s, hs, by simpa using h1⟩
  have hiter : ∀ k : ℕ, ∀ b : B, ∃ s ∈ S, b - s ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro b; simpa using hbase b
    | succ k ih =>
      intro b
      obtain ⟨s, hs, h1⟩ := ih b
      obtain ⟨s', hs', h2⟩ := hstep (k + 1) _ h1
      refine ⟨s + s', S.add_mem hs hs', ?_⟩
      have : b - (s + s') = (b - s) - s' := by ring
      rw [this]
      exact h2
  intro b
  obtain ⟨s, hs, h1⟩ := hiter n b
  have h0 : I ^ (n + 1) = ⊥ := by rw [pow_succ, hIn]; simp
  rw [h0, Ideal.mem_bot, sub_eq_zero] at h1
  obtain ⟨p, hp⟩ := hs
  exact ⟨p, by rw [hp, h1]⟩



