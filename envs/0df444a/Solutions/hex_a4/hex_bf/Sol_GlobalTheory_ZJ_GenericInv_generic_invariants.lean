-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.generic_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:06.892477+00:00
-- url     : https://prove2.me/submissions/585bbb35-c261-4202-a75f-8a74699a2d65

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_a6.hex_42.Thm_GlobalTheory_ZJ_GenericInv_exists_clear
import Theorems.hex_1f.hex_9f.Thm_GlobalTheory_ZJ_GenericInv_one_tmul_mem_range
import Theorems.hex_22.hex_f2.Thm_GlobalTheory_ZJ_GenericInv_isPushout_sections
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ZJ_GenericInv_exists_scal_mul_inv
import Theorems.hex_ef.hex_ef.Thm_GlobalTheory_ZJ_GenericInv_hasWt_fibre
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_40.hex_d8.Thm_GlobalTheory_ZJ_SplitPull_appLE_appLE_top
import Theorems.hex_5f.hex_3d.Thm_GlobalTheory_ZJ_charUnit_zero_val
import Theorems.hex_80.hex_85.Thm_GlobalTheory_exists_smul_mem_of_dense_fibres
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (C : Charts G.left) (d : ℕ) (c : Fin d → C.Cl) (Sg : Set (Sp R)) [IsAffineHom (pullback.fst G.hom (Out.jK R))], Dense Sg → C.SplitOn c Sg → ∀ (a) (j : Fin d → C.I), C.Based c a j → ∀ i : splitTorus (Sp (FractionRing R)) (Fin d → ℤ) ⟶ ((Over.pullback (Out.jK R)).obj G), Charts.KerIs (H := ((Over.pullback (Out.jK R)).obj G)) (C.pull (pullback.fst G.hom (Out.jK R))) a j i → (∀ a', Stable i ((C.pull (pullback.fst G.hom (Out.jK R))).W a')) → ∀ a' (u : Γ(((Over.pullback (Out.jK R)).obj G).left, (C.pull (pullback.fst G.hom (Out.jK R))).W a')), HasWt i _ u 0 → u ∈ Subring.closure (Set.range (((Over.pullback (Out.jK R)).obj G).hom.appLE ⊤ ((C.pull (pullback.fst G.hom (Out.jK R))).W a') le_top).hom ∪ {v | ∃ j', C.wt j' = C.c₀ ∧ v = (C.pull (pullback.fst G.hom (Out.jK R))).r a' j'}) := by
  intro R _ _ _ G _ _ _ _ _ C d c Sg _ hD hS a j hB i hi _ a' u hu
  change Γ(pullback G.hom (Out.jK R), pullback.fst G.hom (Out.jK R) ⁻¹ᵁ C.W a') at u
  let φ : CommRingCat.of R ⟶ Γ(G.left, C.W a') := (Scheme.ΓSpecIso (.of R)).inv ≫ G.hom.appLE ⊤ (C.W a') le_top
  letI : Algebra R Γ(G.left, C.W a') := φ.hom.toAlgebra
  have : Algebra.FiniteType R Γ(G.left, C.W a') :=
    (G.hom.finiteType_appLE (isAffineOpen_top _) (C.aff a') le_top).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  have po := isPushout_sections (CommRingCat.ofHom (algebraMap R (FractionRing R))) G.hom (C.aff a')
  obtain ⟨s, x, hs, hx⟩ := exists_clear po u
  set p := (pullback.fst G.hom (Out.jK R)).app (C.W a') with hp
  set q := (pullback.snd G.hom (Out.jK R)).appLE ⊤ (pullback.fst G.hom (Out.jK R) ⁻¹ᵁ C.W a') le_top with hq
  have hw : ∀ r : R, p.hom (φ.hom r) =
      q.hom ((Scheme.ΓSpecIso (.of (FractionRing R))).inv.hom (algebraMap R (FractionRing R) r)) :=
    fun r => congrArg (fun k => k.hom r) po.w
  change p.hom (φ.hom s) * u = p.hom x at hx
  obtain ⟨b, hb0, hb⟩ := exists_scal_mul_inv C hB.1 (C.W a') x (by
    intro Y k g hk h h'
    obtain ⟨t, rfl⟩ := (hi.2.1 Y k).1 hk
    have h0 := hu Y t g h h'
    rw [charUnit_zero_val, map_one, _root_.one_mul] at h0
    have e : ∀ (z : Y ⟶ (Over.pullback (Out.jK R)).obj G) hz v,
        (z.left.appLE (pullback.fst G.hom (Out.jK R) ⁻¹ᵁ C.W a') ⊤ hz).hom (q.hom v) = Y.hom.appTop.hom v :=
      fun z hz v => appLE_appLE_top _ _ _ (Over.w z) _ _ _
    rw [← hp, ← hx, hw, map_mul, map_mul]
    exact congrArg₂ (· * ·) ((e _ _ _).trans (e _ _ _).symm) h0)
  let T : Set Γ(G.left, C.W a') := Set.range fun l : {l // C.wt l = C.c₀} => C.r a' l.1
  obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_dense_fibres R Γ(G.left, C.W a') (Algebra.adjoin R T) x
    (Sg ∩ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)))
    (Subalgebra.fg_def.2 ⟨T, Set.finite_range _, rfl⟩)
    (Dense.inter_of_isOpen_right (X := PrimeSpectrum R) hD
      ((PrimeSpectrum.basicOpen b).isOpen.dense ⟨⊥, hb0⟩) (PrimeSpectrum.basicOpen b).isOpen) (by
    rintro P ⟨hP, hPb⟩
    obtain ⟨K, _, t, _, ht, -, i', hT⟩ := hS P hP
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective t
    letI : Algebra R K := ψ.hom.toAlgebra
    have hker : RingHom.ker (algebraMap R K) = P.asIdeal := by
      have : Spec.map ψ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) = P := ht.le (Set.mem_range_self _)
      rw [← this]
      rfl
    refine ⟨K, inferInstance, inferInstance, hker, ?_⟩
    have hg := hT.gen a' _ (hasWt_fibre C ψ hB.1 (fun e => hPb (hker.le e)) hb hT)
    refine one_tmul_mem_range (isPushout_sections ψ G.hom (C.aff a')) T x (Subring.closure_mono ?_ hg)
    rintro _ (⟨w, rfl⟩ | ⟨l, hl, rfl⟩)
    · refine Or.inl ⟨(Scheme.ΓSpecIso (.of K)).hom.hom w, ?_⟩
      rw [CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply]
      rfl
    · exact Or.inr ⟨_, ⟨⟨l, hl⟩, rfl⟩, rfl⟩)
  set B := Subring.closure (Set.range q.hom ∪ {v | ∃ j', C.wt j' = C.c₀ ∧ v = p.hom (C.r a' j')}) with hBdef
  change u ∈ B
  have h1 : ∀ y ∈ Algebra.adjoin R T, p.hom y ∈ B := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact Subring.subset_closure (Or.inr ⟨l.1, l.2, rfl⟩)
    | algebraMap r => exact Subring.subset_closure (Or.inl ⟨_, (hw r).symm⟩)
    | add y z _ _ hy hz => rw [map_add]; exact B.add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact B.mul_mem hy hz
  have h2 := h1 _ hr
  have hne : algebraMap R (FractionRing R) (r * s) ≠ 0 := fun e =>
    mul_ne_zero hr0 hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R (FractionRing R)) _ e)
  have h3 : u = q.hom ((Scheme.ΓSpecIso (.of (FractionRing R))).inv.hom (algebraMap R (FractionRing R) (r * s))⁻¹) *
      p.hom (r • x) := by
    rw [Algebra.smul_def, map_mul p.hom, ← hx, ← _root_.mul_assoc, ← _root_.mul_assoc]
    change u = _ * p.hom (φ.hom r) * _ * _
    rw [hw, hw, ← map_mul q.hom, ← map_mul q.hom, ← map_mul, ← map_mul, _root_.mul_assoc _⁻¹, ← map_mul, inv_mul_cancel₀ hne,
      map_one, map_one, _root_.one_mul]
  rw [h3]
  exact B.mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩)) h2
end GlobalTheory.ZJ.GenericInv
