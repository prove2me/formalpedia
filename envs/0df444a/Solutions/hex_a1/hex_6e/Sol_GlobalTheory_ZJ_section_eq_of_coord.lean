-- Prove2me | solution 1 for GlobalTheory.ZJ.section_eq_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:49:05.560926+00:00
-- url     : https://prove2.me/submissions/7828ef9a-17db-4330-9cf6-a1bd993a4cbc

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_ZJ_exists_reduced_fibre_localRing
import Theorems.hex_3f.hex_dd.Thm_GlobalTheory_ZJ_ptVal_comp
import Theorems.hex_97.hex_85.Thm_GlobalTheory_ZJ_exists_stalk_hom
import Theorems.hex_53.hex_2e.Thm_GlobalTheory_ZJ_const_mod_coord
import Theorems.hex_88.hex_88.Thm_GlobalTheory_ZJ_spMap_comp_closedPoint
import Theorems.hex_8a.hex_24.Thm_GlobalTheory_algHom_eq_of_reduction_eq_of_coords_eq
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution {G Z X : Scheme.{0}} (q : G ⟶ Z) (W : G.Opens) (w : G) (hw : w ∈ W) {g : ℕ}
    (u : Fin g → Γ(G, W))
    (hc : IsLocalRing.maximalIdeal (G.presheaf.stalk w) =
      Ideal.span (Set.range fun i => (G.presheaf.germ W w hw).hom (u i)) ⊔
      ((IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom).radical)
    {O : Type} [CommRing O] [IsLocalRing O]
    (hk : ∀ x : IsLocalRing.ResidueField O, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1)
    (x : X ⟶ Sp O) [Smooth x] (F : X ⟶ G) (y : Sp O ⟶ Z) (hF : F ≫ q = x ≫ y)
    (hmono : ∀ (T : Scheme.{0}) (α β : T ⟶ X) (r : T ⟶ Sp (IsLocalRing.ResidueField O)),
      α ≫ x = r ≫ spMap (IsLocalRing.residue O) → β ≫ x = r ≫ spMap (IsLocalRing.residue O) →
      α ≫ F = β ≫ F → α = β)
    (c c' : Sp O ⟶ X) (hcx : c ≫ x = 𝟙 _) (hcx' : c' ≫ x = 𝟙 _) (a a' : Sp O ⟶ W.toScheme)
    (ha : c ≫ F = a ≫ W.ι) (ha' : c' ≫ F = a' ≫ W.ι)
    (hw' : (a ≫ W.ι) (IsLocalRing.closedPoint O) = w)
    (hr : spMap (IsLocalRing.residue O) ≫ a = spMap (IsLocalRing.residue O) ≫ a')
    (hu : ∀ i, (ptVal W a).hom (u i) = (ptVal W a').hom (u i)) : c = c' := by
  have hcr : spMap (IsLocalRing.residue O) ≫ c = spMap (IsLocalRing.residue O) ≫ c' :=
    hmono _ _ _ (𝟙 _) (by simp [hcx]) (by simp [hcx']) (by simp only [Category.assoc, ha, ha', reassoc_of% hr])
  have hpt : ∀ d : Sp O ⟶ X, d (IsLocalRing.closedPoint O) =
      (spMap (IsLocalRing.residue O) ≫ d) (IsLocalRing.closedPoint (IsLocalRing.ResidueField O)) :=
    fun d => (spMap_comp_closedPoint _ d).symm
  have hcc : c' (IsLocalRing.closedPoint O) = c (IsLocalRing.closedPoint O) := by
    rw [hpt, hpt, hcr]
  obtain ⟨B, jj, _, hjj, hjjW⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := c (IsLocalRing.closedPoint O)) (U := F ⁻¹ᵁ W) (by
      change F (c _) ∈ W
      have e : F (c (IsLocalRing.closedPoint O)) = w :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans (by rw [ha]; exact hw')
      exact e ▸ hw)
  have hrange : ∀ d : Sp O ⟶ X, d (IsLocalRing.closedPoint O) ∈ Set.range jj → Set.range d ⊆ Set.range jj := by
    rintro d hd _ ⟨z, rfl⟩
    have := Scheme.preimage_eq_top_of_closedPoint_mem (R := .of O) d (U := jj.opensRange) hd
    have hz : z ∈ d ⁻¹ᵁ jj.opensRange := by rw [this]; trivial
    exact hz
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (jj ≫ x)
  obtain ⟨σ, hσ⟩ := Spec.map_surjective (IsOpenImmersion.lift jj c (hrange c hjj))
  obtain ⟨σ', hσ'⟩ := Spec.map_surjective (IsOpenImmersion.lift jj c' (hrange c' (hcc ▸ hjj)))
  replace hσ : Spec.map σ ≫ jj = c := by rw [hσ, IsOpenImmersion.lift_fac]
  replace hσ' : Spec.map σ' ≫ jj = c' := by rw [hσ', IsOpenImmersion.lift_fac]
  let n : Spec B ⟶ W.toScheme := IsOpenImmersion.lift W.ι (jj ≫ F) (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hjjW ⟨z, rfl⟩)
  have hn : n ≫ W.ι = jj ≫ F := IsOpenImmersion.lift_fac _ _ _
  have hna : Spec.map σ ≫ n = a := by
    rw [← cancel_mono W.ι, Category.assoc, hn, reassoc_of% hσ, ha]
  have hna' : Spec.map σ' ≫ n = a' := by
    rw [← cancel_mono W.ι, Category.assoc, hn, reassoc_of% hσ', ha']
  let _ : Algebra O B := φ.hom.toAlgebra
  have hsm : Algebra.Smooth O B := by
    have : Smooth (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 this
  have hsec : ∀ (τ : B ⟶ CommRingCat.of O) (d : Sp O ⟶ X), Spec.map τ ≫ jj = d → d ≫ x = 𝟙 _ →
      ∀ r : O, τ.hom (φ.hom r) = r := by
    intro τ d h1 h2 r
    have : φ ≫ τ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ, reassoc_of% h1, h2, Spec.map_id]
    exact congr(($this).hom r)
  let s : B →ₐ[O] O := ⟨σ.hom, hsec σ c hσ hcx⟩
  let s' : B →ₐ[O] O := ⟨σ'.hom, hsec σ' c' hσ' hcx'⟩
  obtain ⟨L, _, _, _, π, κ, ε, h1, h2, h3, h4, h5⟩ := exists_reduced_fibre_localRing s
  have e1 : Spec.map (CommRingCat.ofHom π : B ⟶ .of L) ≫ Spec.map φ =
      spMap κ ≫ spMap (IsLocalRing.residue O) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) h1
  have e2 : spMap ε ≫ Spec.map (CommRingCat.ofHom π : B ⟶ .of L) =
      spMap (IsLocalRing.residue O) ≫ Spec.map σ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) h2
  have e3 : spMap ε ≫ spMap κ = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact h3 x
  have hεloc : IsLocalHom ε := ⟨fun z hz => h4 z hz.ne_zero⟩
  have hm : ((Spec.map (CommRingCat.ofHom π : B ⟶ .of L) ≫ n) ≫ W.ι) (IsLocalRing.closedPoint L) = w := by
    refine (spMap_comp_closedPoint ε _).symm.trans ?_
    rw [Category.assoc, reassoc_of% e2, reassoc_of% hna]
    exact (spMap_comp_closedPoint _ _).trans hw'
  let uB : Fin g → B := fun i => (ptVal W n).hom (u i)
  have hI : (Ideal.span (Set.range uB)).map π = Ideal.span (Set.range fun i =>
      (ptVal W (Spec.map (CommRingCat.ofHom π : B ⟶ .of L) ≫ n)).hom (u i)) := by
    rw [Ideal.map_span, ← Set.range_comp, ptVal_comp]
    rfl
  have key := const_mod_coord q W w hw u hc hk κ ε h3 h4 _ hm (spMap (IsLocalRing.residue O) ≫ y)
    (by rw [Category.assoc, reassoc_of% hn, hF, reassoc_of% hφ.symm, reassoc_of% e1]) _ hI
  generalize hI' : (Ideal.span (Set.range uB)).map π = I at key
  have key2 : spMap (Ideal.Quotient.mk I) ≫ Spec.map (CommRingCat.ofHom π : B ⟶ .of L) =
      spMap (Ideal.Quotient.mk I) ≫ spMap κ ≫ spMap ε ≫ Spec.map (CommRingCat.ofHom π : B ⟶ .of L) := by
    rw [← cancel_mono jj]
    refine hmono _ _ _ (spMap (Ideal.Quotient.mk I) ≫ spMap κ) ?_ ?_ ?_
    · simp only [Category.assoc, ← hφ, e1]
    · simp only [Category.assoc, ← hφ, e1, reassoc_of% e3]
    · simpa only [Category.assoc, hn] using key
  have key3 : ∀ b : B, π b - κ (ε (π b)) ∈ I := by
    intro b
    simp only [← Spec.map_comp] at key2
    rw [← Ideal.Quotient.eq]
    exact congr(($(Spec.map_injective key2)).hom b)
  have hsu : ∀ i, s (uB i) ∈ IsLocalRing.maximalIdeal O := by
    intro i
    obtain ⟨ψ, hψ, -, h⟩ := exists_stalk_hom W w hw (L := .of O) a hw'
    have e : s (uB i) = ψ.hom ((G.presheaf.germ W w hw).hom (u i)) := by
      have := ptVal_comp W n σ
      rw [hna, ← h] at this
      exact (congr(($this).hom (u i))).symm
    rw [e]
    refine map_nonunit ψ.hom _ ?_
    rw [hc]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hss : s = s' := by
    refine GlobalTheory.algHom_eq_of_reduction_eq_of_coords_eq O B s s' g uB ?_ ?_ ?_
    · intro b
      have : σ ≫ CommRingCat.ofHom (IsLocalRing.residue O) = σ' ≫ CommRingCat.ofHom (IsLocalRing.residue O) := by
        apply Spec.map_injective
        rw [← cancel_mono jj]
        simp only [Spec.map_comp, Category.assoc, hσ, hσ', hcr]
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact congr(($this).hom b)
    · intro i
      have := hu i
      rw [← hna, ← hna', ptVal_comp, ptVal_comp] at this
      exact this
    · intro b hb
      have hb' : ε (π b) = 0 := by
        have : ε (π b) = IsLocalRing.residue O (s b) := congr($h2 b)
        rw [this, hb, map_zero]
      have := key3 b
      rw [hb', map_zero, sub_zero, ← hI'] at this
      obtain ⟨t, ht, htb⟩ := h5 _ _ this
      refine ⟨t, ht, SetLike.le_def.1 ?_ htb⟩
      refine sup_le (Ideal.span_le.2 ?_) le_sup_right
      rintro _ ⟨i, rfl⟩
      have : uB i = (uB i - algebraMap O B (s (uB i))) + algebraMap O B (s (uB i)) := by ring
      rw [SetLike.mem_coe, this]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, ?_⟩))
        (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ?_))
      · simp
      · simpa using hsu i
  have : σ = σ' := by
    ext b
    exact congr($hss b)
  rw [← hσ, ← hσ', this]
end GlobalTheory.ZJ
