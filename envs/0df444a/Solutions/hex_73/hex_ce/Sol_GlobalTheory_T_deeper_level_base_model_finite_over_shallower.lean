-- Prove2me | solution 1 for GlobalTheory.T.deeper_level_base_model_finite_over_shallower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:04:48.116509+00:00
-- url     : https://prove2.me/submissions/827e63a3-dfe6-40f7-9ffe-5884c90cd599

import Mathlib
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeeperLevelBaseModelFiniteOverShallower
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeeperLevelBaseModelFiniteOverShallowerStatement
import Theorems.hex_1c.hex_74.Thm_GlobalTheory_BaseTransition_ded
import Theorems.hex_c2.hex_59.Thm_GlobalTheory_BaseTransition_dense_part
import Theorems.hex_42.hex_a5.Thm_GlobalTheory_BaseTransition_fib_comp
import Theorems.hex_cb.hex_93.Thm_GlobalTheory_BaseTransition_fib_of_comp
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_BaseTransition_fib_of_surj
import Theorems.hex_f1.hex_fa.Thm_GlobalTheory_BaseTransition_isFinite_lift
import Theorems.hex_28.hex_9d.Thm_GlobalTheory_BaseTransition_isProper_of_proj
import Theorems.hex_d9.hex_94.Thm_GlobalTheory_BaseTransition_isReduced_of_normal
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_BaseTransition_isReduced_open
import Theorems.hex_71.hex_15.Thm_GlobalTheory_BaseTransition_j_s
import Theorems.hex_b1.hex_25.Thm_GlobalTheory_BaseTransition_levComp_comp
import Theorems.hex_ba.hex_4b.Thm_GlobalTheory_BaseTransition_mono_spMap
import Theorems.hex_77.hex_57.Thm_GlobalTheory_BaseTransition_spMap_spMap
import Theorems.hex_98.hex_19.Thm_GlobalTheory_T_cmModelCoefficient_inclusions_etale_openImmersion
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_T_exists_desc_of_dense_preimmersion
import Theorems.hex_5f.hex_69.Thm_GlobalTheory_T_exists_finite_etale_surjective_levelMap
import Theorems.hex_12.hex_71.Thm_GlobalTheory_T_exists_semiAbelianTripleMap_extending_modelMap
import Theorems.hex_8c.hex_55.Thm_GlobalTheory_T_map_to_universalObject_unique
import Theorems.hex_63.hex_fc.Thm_GlobalTheory_existsUnique_lift_of_densePart
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.BaseTransition
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem baseModel_above : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l₀' : Level H) (B : BaseModel T l₀) (B' : BaseModel T l₀'), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l₀' → ∃ (b : RZ H (n * l₀.M) 1 →+* RZ H (n * l₀'.M) 1) (r : (Xo l₀').X ⟶ (Xo l₀).X) (ν : SABMap (Xo l₀').univ.t (Xo l₀).univ.t r), IsInc (RZ H (n * l₀.M) 1).subtype (RZ H (n * l₀'.M) 1).subtype b ∧ LevComp (Xo l₀').univ (Xo l₀).univ r ν ∧ Nonempty (B'.C.Above B.C b r ν) := by
  intro hR L₁ L₂ L₃ E _ _ _ H D Xo n N T hN l₀ l₀' B B' hn ⟨e, he⟩ hd
  have hM : 0 < l₀.M := lt_of_lt_of_le (by norm_num) l₀.three_le
  have hM' : 0 < l₀'.M := lt_of_lt_of_le (by norm_num) l₀'.three_le
  have hS : 0 < n * l₀.M := Nat.mul_pos hn hM
  have hS' : 0 < n * l₀'.M := Nat.mul_pos hn hM'
  have hN0 : 0 < N := B.A_eq ▸ B.l₁.A_pos
  have hSS : n * l₀.M ∣ n * l₀'.M := Nat.mul_dvd_mul_left n hd.1
  have he₀ : N ∣ (n * l₀.M) ^ e := he.trans (pow_dvd_pow_of_dvd (Dvd.intro _ rfl) e)
  have he₁ : N ∣ (n * l₀'.M) ^ e := he.trans (pow_dvd_pow_of_dvd (Dvd.intro _ rfl) e)
  obtain ⟨b, hb⟩ := (GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H _ _ 1 1 e hS' one_pos hSS dvd_rfl).1
  obtain ⟨b₁, hb₁⟩ := (GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H _ _ N N e hS' hN0 hSS dvd_rfl).1
  have hd₁ : B.l₁.Dvd B'.l₁ := ⟨by rw [B.M_eq, B'.M_eq]; exact hd.1, by rw [B.Mb_eq, B'.Mb_eq]; exact hd.2.1,
    by rw [B.A_eq, B'.A_eq]⟩
  have hdB : l₀.Dvd B.l₁ := ⟨by rw [B.M_eq], by rw [B.Mb_eq], by rw [B.A_one]; exact one_dvd _⟩
  have hdB' : l₀'.Dvd B'.l₁ := ⟨by rw [B'.M_eq], by rw [B'.Mb_eq], by rw [B'.A_one]; exact one_dvd _⟩
  obtain ⟨k, r, ν, hr, hk, hlev, -⟩ := GlobalTheory.T.exists_finite_etale_surjective_levelMap E H D Xo hN l₀ l₀' hd
  obtain ⟨k₁, r₁, ν₁, hr₁, hk₁, hlev₁, -⟩ := GlobalTheory.T.exists_finite_etale_surjective_levelMap E H D Xo hN B.l₁ B'.l₁ hd₁
  have dO := (ded l₀ _ e 1 B.A_one hS (one_dvd _)).2 B.β B.β_inc
  obtain ⟨ft', dO'⟩ := ded l₀' _ e 1 B'.A_one hS' (one_dvd _)
  replace dO' := dO' B'.β B'.β_inc
  have dO₁' := (ded B'.l₁ _ e N B'.A_eq hS' he₁).2 B'.β₁ B'.β₁_inc
  obtain ⟨ln', pre', fl', dom', qc'⟩ := dense_part B'.C dO'
  obtain ⟨ln₁', pre₁', fl₁', dom₁', qc₁'⟩ := dense_part B'.C₁ dO₁'
  have pr := isProper_of_proj B.C.proj
  have pr' := isProper_of_proj B'.C.proj
  have pr₁' := isProper_of_proj B'.C₁.proj
  have red' := isReduced_of_normal B'.C.normal
  have red₁' := isReduced_of_normal B'.C₁.normal

  have q₁ : k₁.comp B.β₁ = B'.β₁.comp b₁ := RingHom.ext fun x => Subtype.ext <|
    ((hk₁ _).trans (B.β₁_inc x)).trans ((B'.β₁_inc _).trans (hb₁ x)).symm
  have q₂ : b₁.comp B.b' = B'.b' := RingHom.ext fun x => Subtype.ext <|
    ((hb₁ _).trans (B.b'_inc x)).trans (B'.b'_inc x).symm
  have q₃ : b₁.comp B.b = B'.b.comp b := RingHom.ext fun x => Subtype.ext <|
    ((hb₁ _).trans (B.b_inc x)).trans ((B'.b_inc _).trans (hb x)).symm
  have q₄ : k.comp B.β = B'.β.comp b := RingHom.ext fun x => Subtype.ext <|
    ((hk _).trans (B.β_inc x)).trans ((B'.β_inc _).trans (hb x)).symm

  have ha : r₁ ≫ T.a B.l₁ B.A_eq = T.a B'.l₁ B'.A_eq := by
    refine (T.compat B.l₁ B'.l₁ B.A_eq B'.A_eq r₁ ν₁ k₁ hk₁ hr₁ fun x => ?_).1
    have := hlev₁.2 x
    rwa [B.A_eq, B'.A_eq, Nat.div_self hN0, pow_one] at this
  have w : B'.q ≫ T.s = (B'.C₁.s ≫ spMap b₁) ≫ spMap B.b' := by
    rw [B'.q_over, Category.assoc, spMap_spMap, q₂]
  have hrs₁ : r₁ ≫ B.C₁.j ≫ B.C₁.s = B'.C₁.j ≫ B'.C₁.s ≫ spMap b₁ := by
    rw [j_s, ← Category.assoc, hr₁, ← Category.assoc B'.C₁.j, j_s, Category.assoc, Category.assoc, spMap_spMap,
      spMap_spMap, q₁]
  have hrs : r ≫ B.C.j ≫ B.C.s = B'.C.j ≫ B'.C.s ≫ spMap b := by
    rw [j_s, ← Category.assoc, hr, ← Category.assoc B'.C.j, j_s, Category.assoc, Category.assoc, spMap_spMap,
      spMap_spMap, q₄]
  have qf := B.q_fin
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := GlobalTheory.existsUnique_lift_of_densePart B'.C₁.X _ _ B.C₁.X B'.C₁.j B'.C₁.normal pre₁' fl₁'
    dom₁' qc₁' (pullback.lift B.q B.C₁.s B.q_over) (pullback.lift B'.q _ w) (r₁ ≫ B.C₁.j) inferInstance (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, B.q_j, B'.q_j, ha]
      · simp only [Category.assoc, pullback.lift_snd, hrs₁])
  have hq : h ≫ B.q = B'.q := by
    have := congrArg (· ≫ pullback.fst _ _) h₂
    simpa only [Category.assoc, pullback.lift_fst] using this
  have hs : h ≫ B.C₁.s = B'.C₁.s ≫ spMap b₁ := by
    have := congrArg (· ≫ pullback.snd _ _) h₂
    simpa only [Category.assoc, pullback.lift_snd] using this
  have hf : (h ≫ B.above.π) ≫ B.C.s = B'.above.π ≫ B'.C.s ≫ spMap b := by
    rw [Category.assoc, B.above.π_over, ← Category.assoc, hs, ← Category.assoc, B'.above.π_over, Category.assoc,
      Category.assoc, spMap_spMap, spMap_spMap, q₃]

  have sq : r₁ ≫ B.r = B'.r ≫ r := by
    obtain ⟨m₁, hm₁⟩ := levComp_comp hdB hd₁ B.lev hlev₁
    obtain ⟨m₂, hm₂⟩ := levComp_comp hd hdB' hlev B'.lev
    refine (GlobalTheory.T.map_to_universalObject_unique L₁ L₂ L₃ E H D l₀ B'.l₁ (Xo l₀) _ _ _ _ (Xo B'.l₁).univ _ _ m₁ m₂
      (isReduced_open B'.C₁ dO₁') ?_ hm₁ hm₂).1
    have := mono_spMap dO
    rw [← cancel_mono (spMap B.β)]
    simp only [Category.assoc, ← j_s B.C]
    rw [hrs, ← Category.assoc B.r, ← B.above.j_comm, ← Category.assoc B'.r, ← B'.above.j_comm, Category.assoc,
      Category.assoc, ← hf, ← Category.assoc r₁, ← h₁]
    simp only [Category.assoc]

  have fin : ∀ {l : Level H} (B : BaseModel T l), IsFinite B.above.π := by
    intro l B
    have hS : 0 < n * l.M := Nat.mul_pos hn (lt_of_lt_of_le (by norm_num) l.three_le)
    have := (((GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H _ _ 1 N e hS hN0 dvd_rfl (one_dvd _)).2 B.b B.b_inc).1 rfl
      (he.trans (pow_dvd_pow_of_dvd (Dvd.intro _ rfl) e))).1
    have := B.above.fin
    rw [← pullback.lift_fst B.above.π B.C₁.s B.above.π_over]
    infer_instance
  have fπ := fin B
  have fπ' := fin B'
  have rs := B'.r_surj
  have sπ' : Surjective B'.above.π := by
    have : IsDominant (B'.C₁.j ≫ B'.above.π) := by rw [B'.above.j_comm]; infer_instance
    have : IsDominant B'.above.π := IsDominant.of_comp B'.C₁.j _
    exact surjective_of_isDominant_of_isClosed_range _ B'.above.π.isClosedMap.isClosed_range
  obtain ⟨f, hf₁, hf₂⟩ := GlobalTheory.T.exists_desc_of_dense_preimmersion _ _ _ _ _ _ B'.above.π B'.C₁.j B'.C.j B'.r (B'.C.s ≫ spMap b) B.C.s
    (h ≫ B.above.π) (r ≫ B.C.j) B'.C.normal red₁' fπ' sπ' rs dom₁' qc₁' pre' fl' dom' qc' inferInstance
    inferInstance B'.above.j_comm
    (by rw [← Category.assoc, h₁, Category.assoc, B.above.j_comm, ← Category.assoc, sq, Category.assoc]) hf
    (by rw [Category.assoc, hrs])
  have fo : f ≫ B.C.s = B'.C.s ≫ spMap b :=
    ext_of_isDominant B'.C.j (by rw [← Category.assoc, hf₁, Category.assoc, hrs])
  obtain ⟨mu, hmu⟩ := GlobalTheory.T.exists_semiAbelianTripleMap_extending_modelMap hR E H _ _ _ _ _ _ _ _ _ _ _ _ B.C B'.C r ν f dO' ft' (Xo l₀').univ.proper hf₁
  refine ⟨b, r, ν, hb, hlev, ⟨⟨f, fo, isFinite_lift _ _ _ _ fo ?_, mu, hf₁, hmu⟩⟩⟩
  have fq : ∀ z, (B'.q ⁻¹' {z}).Finite := by
    have := (((GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H n _ N N e hS' hN0 (Dvd.intro _ rfl) dvd_rfl).2 B'.b' B'.b'_inc).2 rfl).1
    have := B'.q_fin
    intro z
    rw [← pullback.lift_fst B'.q B'.C₁.s B'.q_over]
    exact Scheme.Hom.finite_preimage_singleton _ z
  exact fib_of_surj _ _ hf₂ (fib_comp _ _ (fib_of_comp _ _ hq fq) B.above.π.finite_preimage_singleton)
end GlobalTheory.BaseTransition
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l₀' : Level H) (B : BaseModel T l₀) (B' : BaseModel T l₀'), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l₀' → ∃ (b : RZ H (n * l₀.M) 1 →+* RZ H (n * l₀'.M) 1) (r : (Xo l₀').X ⟶ (Xo l₀).X) (ν : SABMap (Xo l₀').univ.t (Xo l₀).univ.t r), IsInc (RZ H (n * l₀.M) 1).subtype (RZ H (n * l₀'.M) 1).subtype b ∧ LevComp (Xo l₀').univ (Xo l₀).univ r ν ∧ Nonempty (B'.C.Above B.C b r ν) := by
  first | exact @GlobalTheory.BaseTransition.baseModel_above | exact GlobalTheory.BaseTransition.baseModel_above | (intros; apply GlobalTheory.BaseTransition.baseModel_above <;> assumption)
