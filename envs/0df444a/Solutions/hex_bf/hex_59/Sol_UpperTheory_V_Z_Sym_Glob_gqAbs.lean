-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.gqAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:28:12.19383+00:00
-- url     : https://prove2.me/submissions/5b440550-c1ba-44d3-baee-217a4e7224dc

import Definitions.hex_e4.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_GqMass
import Definitions.hex_29.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_OrbProd
import Definitions.hex_1a.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_SmulMkIff
import Theorems.hex_56.hex_38.Thm_UpperTheory_V_Z_Sym_Glob_rpg_ext
import Theorems.hex_54.hex_51.Thm_UpperTheory_V_Z_Sym_Glob_mem_box
import Theorems.hex_c0.hex_d2.Thm_UpperTheory_V_Z_Sym_Glob_smul_mk_iff
import Theorems.hex_c3.hex_eb.Thm_UpperTheory_V_Z_Sym_Glob_rpg_hom
import Theorems.hex_0a.hex_a5.Thm_UpperTheory_V_Z_Sym_Tf_gqMass
import Theorems.hex_71.hex_5d.Thm_UpperTheory_V_Z_Sym_Tf_orbProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MulAction
namespace UpperTheory.V.Z.Sym.Glob
variable {I G : Type} [Group G] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)}
private theorem box_relIndex_ne_zero_of_local {T : Type} [Group T] {Tv : I → Type} [∀ v, Group (Tv v)]
    {C₀ : ∀ v, Subgroup (Tv v)} (Q : RPG T Tv C₀) (A B : ∀ v, Subgroup (Tv v))
    (hA : ∀ v, (A v).relIndex (B v) ≠ 0) (hfin : ∀ᶠ v in Filter.cofinite, B v ≤ A v) :
    (Q.box A).relIndex (Q.box B) ≠ 0 := by
  classical
  have key : ∀ F : Finset I, ∃ D : Subgroup T, D.relIndex (Q.box B) ≠ 0 ∧
      ∀ t ∈ D, ∀ v ∈ F, Q.p v t ∈ A v := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨⊤, by simp, fun _ _ v hv => by simp at hv⟩
    | @insert a F _ ih =>
      obtain ⟨D, hD, hDF⟩ := ih
      refine ⟨D ⊓ (A a).comap (Q.p a), Subgroup.relIndex_inf_ne_zero hD ?_, ?_⟩
      · rw [Subgroup.relIndex_comap]
        refine mt (Subgroup.relIndex_eq_zero_of_le_right ?_) (hA a)
        rw [Subgroup.map_le_iff_le_comap]
        intro t ht
        exact (mem_box Q B t).1 ht a
      · intro t ht v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact ht.2
        · exact hDF t ht.1 v hv
  obtain ⟨D, hD, hDF⟩ := key (Filter.eventually_cofinite.1 hfin).toFinset
  refine mt (Subgroup.relIndex_eq_zero_of_le_left (K := Q.box A) ?_)
    (Subgroup.relIndex_inf_ne_zero hD (by simp : (Q.box B).relIndex (Q.box B) ≠ 0))
  intro t ht
  rw [mem_box]
  intro v
  by_cases hv : B v ≤ A v
  · exact hv ((mem_box Q B t).1 ht.2 v)
  · exact hDF t ht.1 v (by simpa using hv)
end UpperTheory.V.Z.Sym.Glob
end

set_option autoImplicit false
open MulAction
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {I G : Type} [Group G] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {T H : Type} [CommGroup T] [Group H] {Tv : I → Type} [∀ v, CommGroup (Tv v)] (U : ∀ v, Subgroup (Gv v))
    {C₀ : ∀ v, Subgroup (Tv v)} (C : ∀ v, Subgroup (Tv v)) (P : RPG G Gv K) (Q : RPG T Tv C₀)
    (ιv : ∀ v, Tv v →* Gv v) (θ : G →* G) (θv : ∀ v, Gv v →* Gv v) (f : G → ℂ) (fv : ∀ v, Gv v → ℂ) (δ : G)
    (φ : H →* T) (j : H →* G) (H₀ : Subgroup H)
    (hj : ∀ h v, P.p v (j h) = ιv v (Q.p v (φ h))) (hθ : ∀ v g, P.p v (θ g) = θv v (P.p v g))
    (hf : ∀ g, f g = ∏ᶠ v, fv v (P.p v g)) (hinv : ∀ v, ∀ u ∈ U v, ∀ x, fv v (u⁻¹ * x * θv v u) = fv v x)
    (hc : ∀ v t, (ιv v t)⁻¹ * P.p v δ * θv v (ιv v t) = P.p v δ) (S : Finset I)
    (hS : ∀ v ∈ S, FinOrb (ιv v) (θv v) (U v) (fv v) (P.p v δ))
    (hoff : ∀ v ∉ S, K v ≤ U v ∧ C₀ v ≤ C v ∧ (C v).map (ιv v) ≤ U v ∧ fv v (P.p v δ) = 1 ∧
      ∀ y, fv v (y⁻¹ * P.p v δ * θv v y) ≠ 0 → ∃ t, ∃ u ∈ U v, y = ιv v t * u)
    (hK : ∀ v ∉ S, (C₀ v).map (ιv v) ≤ K v)
    (hst : ∀ v (y : Gv v ⧸ U v), (stabilizer (Gv v) y).comap (ιv v) ≤ C v ∧ ((stabilizer (Gv v) y).comap (ιv v)).relIndex (C v) ≠ 0)
    (h0 : ∀ z ∈ H₀, ∀ v y, y⁻¹ * P.p v (j z) * y ∈ U v)
    (m1 : (φ.range ⊔ Q.box C).index ≠ 0) (m2 : H₀.relIndex ((Q.box C).comap φ) ≠ 0) :
    gqOn j H₀ (P.box U) (fun y => f (y.out⁻¹ * δ * θ y.out)) =
      mass φ H₀ (Q.box C) * ∏ v ∈ S, orb (ιv v) (C v) (θv v) (U v) (fv v) (P.p v δ) := by
  have hS' : ∀ᶠ v in Filter.cofinite, v ∉ S :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by simpa using hv)
  obtain ⟨ι, hι⟩ := rpg_hom P Q ιv (hS'.mono hK)
  have hjι : j = ι.comp φ :=
    MonoidHom.ext fun z => rpg_ext P fun v => by rw [hj, MonoidHom.comp_apply, hι]
  subst hjι
  have hbox : ∀ (g x : G), x • (g : G ⧸ P.box U) = g ↔
      ∀ v, (P.p v g)⁻¹ * P.p v x * P.p v g ∈ U v := by
    intro g x
    rw [smul_mk_iff, mem_box]
    simp only [map_mul, map_inv]
  have hprod := Tf.orbProd I G T Gv Tv K U C₀ C P Q ι ιv θ θv f fv δ hι hθ hf hinv hc S hS hoff
  refine (Tf.gqMass H T G φ ι H₀ (Q.box C) θ (P.box U) f δ ?_ ?_ hprod.1 ?_ m1 m2 ?_ ?_).trans ?_
  · intro u hu x
    rw [hf, hf]
    refine finprod_congr fun v => ?_
    simp only [map_mul, map_inv, hθ]
    exact hinv v _ ((mem_box P U u).1 hu v) _
  · intro t
    exact rpg_ext P fun v => by
      simp only [map_mul, map_inv, hθ, hι]
      exact hc v _
  · intro z hz y
    refine QuotientGroup.induction_on y fun g => ?_
    exact (hbox g _).2 fun v => h0 z hz v _
  · intro y
    refine QuotientGroup.induction_on y fun g _ => ?_
    have hEq : (stabilizer G (g : G ⧸ P.box U)).comap ι =
        Q.box (fun v => (stabilizer (Gv v) ((P.p v g : Gv v ⧸ U v))).comap (ιv v)) := by
      ext t
      rw [Subgroup.mem_comap, mem_stabilizer_iff, hbox, mem_box]
      simp only [Subgroup.mem_comap, mem_stabilizer_iff, smul_mk_iff, hι]
    rw [hEq]
    refine ⟨fun t ht => (mem_box Q C t).2 fun v => (hst v _).1 ((mem_box Q _ t).1 ht v), ?_⟩
    refine box_relIndex_ne_zero_of_local Q _ C (fun v => (hst v _).2) ?_
    refine ((P.ae g).and hS').mono fun v hv t ht => ?_
    obtain ⟨hKU, -, hCU, -⟩ := hoff v hv.2
    rw [Subgroup.mem_comap, mem_stabilizer_iff, smul_mk_iff]
    have hg : P.p v g ∈ U v := hKU hv.1
    exact (U v).mul_mem ((U v).mul_mem ((U v).inv_mem hg) (hCU ⟨t, ht, rfl⟩)) hg
  · intro z hz
    rw [Subgroup.mem_comap, mem_box]
    intro v
    refine (hst v ((1 : Gv v) : Gv v ⧸ U v)).1 ?_
    rw [Subgroup.mem_comap, mem_stabilizer_iff, smul_mk_iff]
    have h1 := h0 z hz v 1
    rwa [MonoidHom.comp_apply, hι] at h1
  · rw [hprod.2]
end UpperTheory.V.Z.Sym.Glob
