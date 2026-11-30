-- Prove2me | solution 1 for GlobalTheory.UnitBallFree.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:49:20.288627+00:00
-- url     : https://prove2.me/submissions/9663c465-a8ea-495e-9419-52a5032a37e6

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsLeastOfDiscrete
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FamEqOnClassOfEq
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Theorems.hex_bd.hex_6d.Thm_GlobalTheory_UnitBallFree_exists_basis_of_coord
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_28.hex_40.Thm_GlobalTheory_exists_representatives_mod_nsmul
import Theorems.hex_c9.hex_e4.Thm_GlobalTheory_fam_eq_on_class_of_eq
import Theorems.hex_e1.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_exists_fam_rep
import Theorems.hex_e3.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_constBF_eq
import Theorems.hex_20.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n1a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnitBallFree
namespace GlobalTheory.UnitBallFree
theorem _root_.solution : GlobalFnsSt → TwistBaseChangeStatement → UUStatement := by
  classical
  intro hG hTw V _ _ _ ϖ hϖ D Q hQ F _ _ v hv hF k hk
  obtain ⟨hinj, e0, he0⟩ := GlobalTheory.exists_representatives_mod_nsmul D.toPre.X k hk
  choose bb hbb using fun i => GlobalTheory.IntegralCoord.main hTw V ϖ hϖ D F v hv k hk (e0 i)
  choose crd crd_spec using fun (s : Fam D.toPre F k) i => ((hbb i).1 (s.s (e0 i))).exists

  have hadd : ∀ (s t : Fam D.toPre F k) i, crd (s + t) i = fun c => crd s i c + crd t i c := by
    intro s t i
    refine ((hbb i).1 _).unique (crd_spec _ i) ?_
    intro j
    rw [add_f, crd_spec s i j, crd_spec t i j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [constBF_eq, constBF_eq, constBF_eq]
    simp only [map_add, resTop, add_mul]
  have hsmul : ∀ (ζ : F) (s : Fam D.toPre F k) i, crd (ζ • s) i = fun c => ζ * crd s i c := by
    intro ζ s i
    refine ((hbb i).1 _).unique (crd_spec _ i) ?_
    intro j
    rw [smul_f, crd_spec s i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [constBF_eq, constBF_eq]
    simp only [map_mul, resTop, _root_.mul_assoc]
  let φ : Fam D.toPre F k →ₗ[F] (Fin (k ^ Module.finrank ℤ D.toPre.X) × Fin (k ^ D.toPre.P.g) → F) :=
    { toFun := fun s p => crd s p.1 p.2
      map_add' := fun s t => by
        funext p
        simp only [hadd, Pi.add_apply]
      map_smul' := fun ζ s => by
        funext p
        simp only [hsmul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }

  have hφ : Function.Injective φ := by
    intro s t h
    apply fam_ext
    intro χ j
    obtain ⟨i, ⟨m, rfl⟩, -⟩ := he0 χ
    have hag : ∀ j, (s.s (e0 i)).f j = (t.s (e0 i)).f j := by
      intro j
      rw [crd_spec s i j, crd_spec t i j]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show crd s i c = crd t i c from congrFun h (i, c)]
    exact GlobalTheory.fam_eq_on_class_of_eq hG V D.toPre F k s t (e0 i) hag m j

  have hcls : ∀ i (a b : D.toPre.X), e0 i + k • a = e0 i + k • b → a = b :=
    fun i a b h => hinj a b (add_left_cancel h)
  choose B hB1 hB2 using fun p : Fin (k ^ Module.finrank ℤ D.toPre.X) × Fin (k ^ D.toPre.P.g) =>
    ReciprocityTheory.ChartRestriction.G.DVR.UUA.exists_fam_rep hG D.tau_bimult k (e0 p.1) (hcls p.1) (bb p.1 p.2)
  have hB : ∀ p, φ (B p) = Pi.single p 1 := by
    rintro ⟨i, c⟩
    funext ⟨i', c'⟩
    show crd (B (i, c)) i' c' = _
    by_cases hi : i' = i
    · subst hi
      have h1 : crd (B (i', c)) i' = Pi.single c 1 := by
        refine ((hbb i').1 _).unique (crd_spec _ i') ?_
        intro j
        rw [hB1, Finset.sum_eq_single c]
        · rw [constBF_eq]
          simp [resTop]
        · intro b _ hb
          rw [constBF_eq]
          simp [resTop, hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h1]
      by_cases hc : c' = c
      · subst hc
        simp
      · have hne : (i', c') ≠ (i', c) := fun h => hc (Prod.ext_iff.1 h).2
        simp [hc, hne]
    · have hz : ∀ j, ((B (i, c)).s (e0 i')).f j = 0 := by
        refine hB2 (i, c) (e0 i') fun mu h => hi ?_
        exact ((he0 (e0 i')).unique ⟨0, by simp⟩ ⟨mu, h.symm⟩)
      have h1 : crd (B (i, c)) i' = 0 := by
        refine ((hbb i').1 _).unique (crd_spec _ i') ?_
        intro j
        rw [hz j]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [constBF_eq]
        simp [resTop]
      have hne : (i', c') ≠ (i, c) := fun h => hi (Prod.ext_iff.1 h).1
      rw [h1]
      simp [hne]

  have hπ : v (algebraMap (FractionRing V) F (algebraMap V (FractionRing V) ϖ)) = ((1 : ℚ) : WithTop ℚ) := by
    have h1 := hv (algebraMap V (FractionRing V) ϖ) 1 ⟨1, by simp⟩
    simpa using h1
  let q : Fin (k ^ Module.finrank ℤ D.toPre.X) × Fin (k ^ D.toPre.P.g) → ℚ :=
    fun p => 0 + (Q (e0 p.1) : ℚ) / k
  have ht := fun p => GlobalTheory.ValuedPrincipal.main F v _ hπ hF (q p)

  have hP : ∀ s, NuGe D Q F v k s 0 ↔ ∀ p, ((q p : ℚ) : WithTop ℚ) ≤ v (φ s p) := by
    intro s
    have hS : ∀ χ : D.toPre.X, ∃ α ∈ Finset.univ.image e0, ∃ m0, χ = α + k • m0 := by
      intro χ
      obtain ⟨i, hi, -⟩ := he0 χ
      exact ⟨e0 i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
    rw [n1a V ϖ hϖ D Q hQ F v hv k hk _ hS s 0]
    constructor
    · rintro h ⟨i, c⟩
      have h1 := h (e0 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [(hbb i).2 _ _ (crd_spec s i)] at h1
      exact h1 c
    · intro h α hα
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hα
      rw [(hbb i).2 _ _ (crd_spec s i)]
      intro c
      exact h (i, c)
  have hr : D.toPre.rank = Module.finrank ℤ D.toPre.X := Nat.add_zero _
  exact exists_basis_of_coord v φ hφ B hB q ht (fun s => NuGe D Q F v k s 0) hP
    ((finCongr (by rw [pow_add, hr])).trans finProdFinEquiv.symm)
end GlobalTheory.UnitBallFree
