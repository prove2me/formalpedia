-- Prove2me | solution 1 for PositivityTheory.Xgn.FramedPointSpecialization.exists_countable_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:37.446157+00:00
-- url     : https://prove2.me/submissions/3e5d6407-c163-4432-837f-cfc4343e5202

import Mathlib
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_36.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtension
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FramedPointSpecialization
namespace PositivityTheory.Xgn.FramedPointSpecialization
theorem _root_.solution {X : Scheme.{0}} {K F : Type} [CommRing K] [Countable K] [Field F] (s : X ⟶ Sp K)
    [LocallyOfFiniteType s] (y : Sp F ⟶ X) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (f : k →+* F) (y₀ : Sp k ⟶ X), y = spMap f ≫ y₀ := by
  obtain ⟨_, ⟨U, hU', rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (y (IsLocalRing.closedPoint F))) isOpen_univ
  have hU : IsAffineOpen U := hU'
  have hr : Set.range y ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [hU.range_fromSpec, Subsingleton.elim p (IsLocalRing.closedPoint F)]
    exact hx
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec y hr)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ s)
  have hft : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hφ]
    infer_instance
  have hc : Countable Γ(X, U) := by
    letI := φ.hom.toAlgebra
    haveI : Algebra.FiniteType K Γ(X, U) := hft
    obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
    haveI : Countable (MvPolynomial (Fin n) K) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    exact hg.countable
  let k : Subfield F := Subfield.closure (Set.range ψ.hom)
  have hk : Countable k := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype
  let ψ₀ : Γ(X, U) →+* k := ψ.hom.codRestrict k fun a => Subfield.subset_closure ⟨a, rfl⟩
  refine ⟨k, inferInstance, hk, k.subtype, spMap ψ₀ ≫ hU.fromSpec, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  have : CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom k.subtype = ψ := by ext a; rfl
  erw [this]
  rw [hψ, IsOpenImmersion.lift_fac]
end PositivityTheory.Xgn.FramedPointSpecialization
