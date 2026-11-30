-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.tie_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:09.012954+00:00
-- url     : https://prove2.me/submissions/4c437922-619f-4966-ba04-d1f3ce7cb212

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_56.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chart_stalk
import Theorems.hex_5c.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_spec_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution (o : Type) [CommRing o] [Algebra o Ω] {κ : Type} (x : κ → Ω)
    (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (B : {c // x c ≠ 0} → Type) [∀ c, CommRing (B c)] (θ : ∀ c, B c →+* Ω)
    (j : ∀ c, Spec (.of (B c)) ⟶ X) [∀ c, IsOpenImmersion (j c)]
    (hinj : ∀ c, Function.Injective (θ c))
    (hrange : ∀ (c : {c // x c ≠ 0}) (a : Ω),
      a ∈ Algebra.adjoin o (Set.range fun i => x i / x c) ↔ a ∈ (θ c).range)
    (hξ : ∀ c, ξ = Spec.map (CommRingCat.ofHom (θ c)) ≫ j c)
    (hcover : ∀ q : X, ∃ c p, j c p = q)
    (hover : ∀ (c d : {c // x c ≠ 0}) (p : Spec (.of (B d))) (s : B d),
      θ d s = x c / x d → s ∉ p.asIdeal → ∃ p', j c p' = j d p)
    (c₀ : {c // x c ≠ 0})
    (hfrac : ∀ a : Ω, ∃ g ∈ Algebra.adjoin o (Set.range fun i => x i / x c₀),
      ∃ h ∈ Algebra.adjoin o (Set.range fun i => x i / x c₀), h ≠ 0 ∧ a = g / h) :
    CoordTie o ξ x ∧ (∀ q : X, genPt ξ ⤳ q) ∧ IsIntegral X := by
  have spec : ∀ c (p : Spec (.of (B c))), genPt ξ ⤳ j c p := by
    intro c p
    have h1 := spec_of_injective (θ c) (hinj c) p
    have h2 := h1.map (j c).continuous
    rw [hξ c]
    exact h2
  have spec' : ∀ q : X, genPt ξ ⤳ q := by
    intro q
    obtain ⟨c, p, rfl⟩ := hcover q
    exact spec c p
  have reg1 : ∀ c p b, θ c b ∈ regAt ξ ⟨j c p, spec c p⟩ := by
    intro c p b
    obtain ⟨φ, h1, -, -⟩ := chart_stalk (θ c) (j c) ξ (hξ c) p (spec c p)
    exact ⟨φ b, h1 b⟩
  have reg2 : ∀ c p a, a ∈ regAt ξ ⟨j c p, spec c p⟩ →
      ∃ u s, s ∉ p.asIdeal ∧ a * θ c s = θ c u := by
    intro c p a ha
    obtain ⟨φ, h1, -, h3⟩ := chart_stalk (θ c) (j c) ξ (hξ c) p (spec c p)
    obtain ⟨t, rfl⟩ := ha
    obtain ⟨u, s, hs, hts⟩ := h3 t
    refine ⟨u, s, hs, ?_⟩
    rw [← h1, ← h1, ← map_mul, hts]
  have inj : ∀ q : Cpt ξ, Function.Injective (genMap ξ q) := by
    rintro ⟨q, hq⟩
    obtain ⟨c, p, rfl⟩ := hcover q
    obtain ⟨φ, h1, h2, h3⟩ := chart_stalk (θ c) (j c) ξ (hξ c) p hq
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨u, s, hs, hts⟩ := h3 t
    have h4 := congrArg (genMap ξ ⟨j c p, hq⟩) hts
    rw [map_mul, ht, zero_mul, h1] at h4
    have h5 : u = 0 := (map_eq_zero_iff (θ c) (hinj c)).1 h4.symm
    rw [h5, map_zero] at hts
    exact (h2 s hs).mul_left_eq_zero.1 hts
  have chart1 : ∀ (c : {c // x c ≠ 0}) p, InChart ξ x c.1 ⟨j c p, spec c p⟩ := by
    intro c p
    refine ⟨c.2, fun c' => ?_⟩
    obtain ⟨b, hb⟩ := (hrange c _).1 (Algebra.subset_adjoin ⟨c', rfl⟩ :
      x c' / x c ∈ Algebra.adjoin o (Set.range fun i => x i / x c))
    rw [← hb]
    exact reg1 c p b
  have chart2 : ∀ (c : {c // x c ≠ 0}) (q : X) (hq : genPt ξ ⤳ q), InChart ξ x c.1 ⟨q, hq⟩ →
      ∃ p, j c p = q := by
    intro c q hq hch
    obtain ⟨d, p, rfl⟩ := hcover q
    obtain ⟨s, hs⟩ := (hrange d _).1 (Algebra.subset_adjoin ⟨c.1, rfl⟩ :
      x c / x d ∈ Algebra.adjoin o (Set.range fun i => x i / x d))
    refine hover c d p s hs ?_
    obtain ⟨u, s', hs', hu⟩ := reg2 d p _ (hch.2 d.1)
    intro hsp
    refine hs' ?_
    have h1 : θ d (s * u) = θ d s' := by
      rw [map_mul, hs, ← hu]
      have hc : x c ≠ 0 := c.2
      have hd : x d ≠ 0 := d.2
      field_simp
    rw [← hinj d h1]
    exact Ideal.mul_mem_right _ _ hsp
  have gen : IsCptGen ξ := by
    have h0 : genMap ξ ⟨genPt ξ, specializes_rfl⟩ = (Scheme.stalkClosedPointTo ξ).hom := by
      have h01 : X.presheaf.stalkSpecializes (specializes_rfl : genPt ξ ⤳ genPt ξ) ≫
          Scheme.stalkClosedPointTo ξ = Scheme.stalkClosedPointTo ξ :=
        (congrArg (· ≫ Scheme.stalkClosedPointTo ξ)
          (TopCat.Presheaf.stalkSpecializes_refl X.presheaf (genPt ξ))).trans (Category.id_comp _)
      exact congrArg (fun k => k.hom) h01
    refine ⟨⟨?_, ?_⟩, inj⟩
    · rw [← h0]
      exact inj _
    · intro a
      obtain ⟨g, hg, h, hh, hne, rfl⟩ := hfrac a
      obtain ⟨g', rfl⟩ := (hrange c₀ _).1 hg
      obtain ⟨h', rfl⟩ := (hrange c₀ _).1 hh
      let p : Spec (.of (B c₀)) := Spec.map (CommRingCat.ofHom (θ c₀)) (IsLocalRing.closedPoint Ω)
      obtain ⟨φ, h1, -, -⟩ := chart_stalk (θ c₀) (j c₀) ξ (hξ c₀) p (spec c₀ p)
      let w : B c₀ → X.presheaf.stalk (genPt ξ) :=
        fun b => (X.presheaf.stalkSpecializes (spec c₀ p)).hom (φ b)
      let f : X.presheaf.stalk (genPt ξ) →+* Ω := (Scheme.stalkClosedPointTo ξ).hom
      haveI : IsLocalHom f := Scheme.isLocalHom_stalkClosedPointTo' ξ
      have hw : ∀ b, f (w b) = θ c₀ b := h1
      have hu : IsUnit (w h') := by
        refine isUnit_of_map_unit f _ ?_
        rw [hw]
        exact isUnit_iff_ne_zero.2 hne
      obtain ⟨v, hv⟩ := hu
      refine ⟨w g' * (↑v⁻¹ : X.presheaf.stalk (genPt ξ)), ?_⟩
      change f (w g' * (↑v⁻¹ : X.presheaf.stalk (genPt ξ))) = _
      rw [map_mul, hw, eq_div_iff hne, mul_assoc, ← hw h', ← hv, ← map_mul, Units.inv_mul, map_one,
        mul_one]
  refine ⟨⟨gen, ?_, ?_, ?_⟩, spec', ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨c, p, rfl⟩ := hcover q
    exact ⟨c.1, chart1 c p⟩
  · intro c hc
    refine ⟨(j ⟨c, hc⟩).opensRange, isAffineOpen_opensRange _, fun q => ⟨?_, ?_⟩⟩
    · rintro ⟨p, rfl⟩
      exact ⟨spec ⟨c, hc⟩ p, chart1 ⟨c, hc⟩ p⟩
    · rintro ⟨hq, hch⟩
      obtain ⟨p, hp⟩ := chart2 ⟨c, hc⟩ q hq hch
      exact ⟨p, hp⟩
  · intro c hc a
    constructor
    · rintro ha ⟨q, hq⟩ hch
      obtain ⟨b, rfl⟩ := (hrange ⟨c, hc⟩ a).1 ha
      obtain ⟨p, rfl⟩ := chart2 ⟨c, hc⟩ q hq hch
      exact reg1 ⟨c, hc⟩ p b
    · intro ha
      refine (hrange ⟨c, hc⟩ a).2 ?_
      let J : Ideal (B ⟨c, hc⟩) :=
        { carrier := {b | θ ⟨c, hc⟩ b * a ∈ (θ ⟨c, hc⟩).range}
          add_mem' := by
            intro b b' hb hb'
            rw [Set.mem_setOf_eq, map_add, add_mul]
            exact add_mem hb hb'
          zero_mem' := by
            rw [Set.mem_setOf_eq, map_zero, zero_mul]
            exact zero_mem _
          smul_mem' := by
            intro r b hb
            rw [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc]
            exact mul_mem ⟨r, rfl⟩ hb }
      have hJ : J = ⊤ := by
        by_contra hne
        obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
        let p : Spec (.of (B ⟨c, hc⟩)) := ⟨m, hm.isPrime⟩
        obtain ⟨u, s, hs, hu⟩ := reg2 ⟨c, hc⟩ p a (ha _ (chart1 ⟨c, hc⟩ p))
        refine hs (hJm ?_)
        have h3 : θ ⟨c, hc⟩ s * a ∈ (θ ⟨c, hc⟩).range := by
          rw [mul_comm, hu]
          exact ⟨u, rfl⟩
        exact h3
      have h1 : (1 : B ⟨c, hc⟩) ∈ J := hJ ▸ Submodule.mem_top
      have h2 : θ ⟨c, hc⟩ 1 * a ∈ (θ ⟨c, hc⟩).range := h1
      rwa [map_one, one_mul] at h2
  · haveI : Nonempty X := ⟨genPt ξ⟩
    haveI : IrreducibleSpace X := by
      have h1 : closure {genPt ξ} = (Set.univ : Set X) :=
        Set.eq_univ_of_forall fun q => specializes_iff_mem_closure.1 (spec' q)
      have h2 := (isIrreducible_singleton (x := genPt ξ)).closure
      rw [h1] at h2
      haveI : PreirreducibleSpace X := ⟨h2.2⟩
      exact ⟨inferInstance⟩
    haveI : ∀ q : X, _root_.IsReduced (X.presheaf.stalk q) := fun q =>
      isReduced_of_injective (genMap ξ ⟨q, spec' q⟩) (inj _)
    haveI : IsReduced X := isReduced_of_isReduced_stalk X
    exact isIntegral_of_irreducibleSpace_of_isReduced X
end GlobalTheory.CompanionTheory.Ar.ClSch
