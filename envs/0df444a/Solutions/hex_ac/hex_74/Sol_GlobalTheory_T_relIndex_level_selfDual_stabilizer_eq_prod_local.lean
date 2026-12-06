-- Prove2me | solution 1 for GlobalTheory.T.relIndex_level_selfDual_stabilizer_eq_prod_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:44.880284+00:00
-- url     : https://prove2.me/submissions/665cedb6-86c0-4cdd-b2e8-69cf0885e724

import Mathlib
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocalStatement
import Theorems.hex_96.hex_b5.Thm_Formalism_IndefR_Fin_Lifts_redSurj_sd
import Theorems.hex_d6.hex_05.Thm_Formalism_IndefR_Fin_Lifts_span_dualSet_eq
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_0f.hex_79.Thm_GlobalTheory_GoodPrimes_eq_or_conj_of_under_eq
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_GoodPrimes_isConjPl_iff
import Theorems.hex_46.hex_c8.Thm_GlobalTheory_ParIndex_blockTri_blkOf_eq
import Theorems.hex_d7.hex_22.Thm_GlobalTheory_ParIndex_gram_det_ne
import Theorems.hex_90.hex_fb.Thm_GlobalTheory_ParIndex_gram_herm
import Theorems.hex_ae.hex_64.Thm_GlobalTheory_ParIndex_hermitianSpace_standard_lattice_span_eq_top
import Theorems.hex_bf.hex_fd.Thm_GlobalTheory_ParIndex_mem_parSub
import Theorems.hex_f6.hex_51.Thm_GlobalTheory_QuadSignLocal_ncard_primesOver
import Theorems.hex_f2.hex_40.Thm_GlobalTheory_T_card_blockUpperTriangularSubgroupOfTopBlock
import Theorems.hex_d5.hex_5a.Thm_GlobalTheory_T_latticeLevel_eq_unitary_inf_frame_stabilizer
import Theorems.hex_ba.hex_6c.Thm_GlobalTheory_TwistTypePlaces_places_split
import Theorems.hex_39.hex_21.Thm_GlobalTheory_index_pi_univ_dep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
namespace GlobalTheory.TwistTypePlaces
private theorem conjPl_ne_and_under_eq_of_ncard_primesOver_two {D : D7} (P : Pl D.host.E)
    (h2 : (Ideal.primesOver (P.under (𝓞 D.host.F)).asIdeal (𝓞 D.host.E)).ncard = 2) :
    Formalism.DivisionValues.conjPl P ≠ P ∧ (Formalism.DivisionValues.conjPl P).under (𝓞 D.host.F) = P.under (𝓞 D.host.F) := by
  rw [GlobalTheory.QuadSignLocal.ncard_primesOver] at h2
  have hsub : {u : HeightOneSpectrum (𝓞 D.host.E) | u.under (𝓞 D.host.F) = P.under (𝓞 D.host.F)} ⊆
      {P, Formalism.DivisionValues.conjPl P} := by
    intro u hu
    rcases GlobalTheory.GoodPrimes.eq_or_conj_of_under_eq hu with hq | hq
    · exact Or.inl hq
    · exact Or.inr hq
  have hle : ({P, Formalism.DivisionValues.conjPl P} : Set (HeightOneSpectrum (𝓞 D.host.E))).ncard ≤
      {u : HeightOneSpectrum (𝓞 D.host.E) | u.under (𝓞 D.host.F) = P.under (𝓞 D.host.F)}.ncard := by
    rw [h2]
    calc ({P, Formalism.DivisionValues.conjPl P} : Set (HeightOneSpectrum (𝓞 D.host.E))).ncard
        ≤ ({Formalism.DivisionValues.conjPl P} : Set (HeightOneSpectrum (𝓞 D.host.E))).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]
  have hS := Set.eq_of_subset_of_ncard_le hsub hle
  refine ⟨fun hc => ?_, ?_⟩
  · rw [hS, hc, Set.pair_eq_singleton, Set.ncard_singleton] at h2
    exact absurd h2 (by decide)
  · have hmem : Formalism.DivisionValues.conjPl P ∈
        {u : HeightOneSpectrum (𝓞 D.host.E) | u.under (𝓞 D.host.F) = P.under (𝓞 D.host.F)} := by
      rw [hS]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact hmem
end GlobalTheory.TwistTypePlaces
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
namespace GlobalTheory.TwistTypePlaces
private theorem isConjPl_lev_of_isConjPl_div {D : D7} {PP PP' : Pl D.host.E} (h : Formalism.L2.DIV.IsConjPl PP PP') :
    Formalism.IndefR.Lev.IsConjPl PP PP' := by
  intro c hc
  exact ⟨Formalism.DivisionValues.cO D.host.E c, (h c (Formalism.DivisionValues.cO D.host.E c) rfl).1 hc, rfl⟩
end GlobalTheory.TwistTypePlaces
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
namespace GlobalTheory.TwistTypePlaces
theorem isSplitSet_union : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ t : T, Formalism.L2.DIV.IsSplitSet (R.Pg ∪ R.Q t) ∧ Disjoint R.Pg (R.Q t) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hC t
  obtain ⟨hdisj, hinj, hcard⟩ := GlobalTheory.TwistTypePlaces.places_split R F hC t
  refine ⟨?_, hdisj⟩
  unfold Formalism.L2.DIV.IsSplitSet
  intro PP hPP PP' hPP' hc

  have hPP' : PP' = Formalism.DivisionValues.conjPl PP := GlobalTheory.GoodPrimes.isConjPl_iff.mp (isConjPl_lev_of_isConjPl_div hc)
  obtain ⟨hne, hund⟩ := conjPl_ne_and_under_eq_of_ncard_primesOver_two PP (hcard PP hPP).1
  have hsame : PP' = PP :=
    hinj (Finset.mem_coe.mpr (hPP' ▸ ‹PP' ∈ R.Pg ∪ R.Q t›)) (Finset.mem_coe.mpr hPP) (by rw [hPP']; exact hund)
  exact hne (hPP' ▸ hsame)
end GlobalTheory.TwistTypePlaces
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.levelPlaces_union_twistPlaces_split_disjoint : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ t : T, Formalism.L2.DIV.IsSplitSet (R.Pg ∪ R.Q t) ∧ Disjoint R.Pg (R.Q t) := by
  first | exact @GlobalTheory.TwistTypePlaces.isSplitSet_union | exact GlobalTheory.TwistTypePlaces.isSplitSet_union | (intros; apply GlobalTheory.TwistTypePlaces.isSplitSet_union <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
noncomputable section
namespace GlobalTheory.ParIndex
theorem relIndex_levV_latLev : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (i : Fin D.R.m) (t : T) (P : LevelP R.Pg D.R.r ℂ) (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (Hl : ∀ PP : ↥R.Pg, Subgroup (GL (Fin D.R.r) (kP PP.1))) (cl : ∀ PP : ↥R.Pg, Hl PP →* ℂˣ), GlobalTheory.Hk3.Core R F → P = LevelP.ofLocal Hl cl → (((GlobalTheory.AdelicScalar.levV R i t P m).relIndex (GlobalTheory.Mass.Levels.latLev (Vc D i)) : ℕ) : ℝ) = (∏ PP ∈ R.Pg.attach, (Nat.card (GL (Fin (Vc D i).rank) (kP PP.1)) : ℝ) / ((Nat.card (Hl PP) : ℝ) * (Nat.card (GL (Fin D.R.t) (kP PP.1)) : ℝ) * (Nat.card (kP PP.1) : ℝ) ^ (D.R.r * D.R.t))) * ∏ PP ∈ R.Q t, (Nat.card (GL (Fin (Vc D i).rank) (kP PP)) : ℝ) / ((Nat.card (GL (Fin D.R.r) (kP PP)) : ℝ) * (Nat.card (GL (Fin D.R.t) (kP PP)) : ℝ) * (Nat.card (kP PP) : ℝ) ^ (D.R.r * D.R.t)) := by
  classical
  intro D G _ _ Pl0 T A Ks _ _ _ R F i t P m Hl cl hC hP
  obtain ⟨c, hB⟩ := hC.lev.βV i
  rw [one_pow] at hB
  have hK := GlobalTheory.T.latticeLevel_eq_unitary_inf_frame_stabilizer D (Vc D i) (R.βV i) _ hB
  obtain ⟨hsplit, hdis⟩ := GlobalTheory.T.levelPlaces_union_twistPlaces_split_disjoint R F hC t
  have hspan : Submodule.span D.host.E ((R.ΛV i : Submodule (𝓞 D.host.E) _) : Set (Fin (Vc D i).rank → D.host.E)) = ⊤ := by
    rw [eq_top_iff, ← hermitianSpace_standard_lattice_span_eq_top D (Vc D i)]
    refine Submodule.span_mono fun x hx => ?_
    have := hB.2.2.2.1 x hx
    rwa [Nat.cast_one, one_smul] at this
  have hdual : dualSet (D.sp.cm.sig : D.host.E →+* D.host.E) (Vc D i).gram (R.ΛV i) = ((R.ΛV i : Submodule (𝓞 D.host.E) _) : Set (Fin (Vc D i).rank → D.host.E)) := by
    have e := Formalism.IndefR.Fin.Lifts.span_dualSet_eq (D.sp.cm.sig : D.host.E →+* D.host.E) (Vc D i).gram (R.ΛV i)
    have h := hB.2.1
    unfold Formalism.L2.Herm.dualL at h
    rw [h] at e
    exact e.symm
  have hn : (Vc D i).rank = D.R.r + D.R.t := by
    rw [D.sp.V_rank _ (Nat.le_add_left _ _) i.2]; rfl
  have hSt : ∀ x ∈ GlobalTheory.Mass.Levels.latLev (Vc D i), x ∈ Formalism.L2.DIV.St (R.βV i) := by
    intro x hx; rw [hK] at hx; exact hx.2
  set Ts := R.Pg ∪ R.Q t with hTs
  let φ : GlobalTheory.Mass.Levels.latLev (Vc D i) →* (∀ PP : ↥Ts, GL (Fin (Vc D i).rank) (kP PP.1)) :=
    { toFun := fun x PP => redFn (R.βV i) PP.1 x
      map_one' := by funext PP; exact redFn_one _
      map_mul' := fun x y => by funext PP; exact redFn_mul (hSt _ x.2) (hSt _ y.2) _ }
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx, hred⟩ := Formalism.IndefR.Fin.Lifts.redSurj_sd D.sp.cm Ts (gram_herm D (Vc D i))
      (isUnit_iff_ne_zero.2 (gram_det_ne D (Vc D i))) hspan hdual hB.1 hsplit y
    exact ⟨⟨x, by rw [hK]; exact hx⟩, funext hred⟩
  let Bl : ∀ PP : ↥Ts, Subgroup (GL (Fin (Vc D i).rank) (kP PP.1)) := fun PP =>
    if h : PP.1 ∈ R.Pg then parSub (r_le_V i) (Hl ⟨PP.1, h⟩) else blockTri (blk2 D.R.r)
  have hBp : ∀ (PP : ↥Ts) (h : PP.1 ∈ R.Pg), Bl PP = parSub (r_le_V i) (Hl ⟨PP.1, h⟩) := fun PP h => dif_pos h
  have hBn : ∀ (PP : ↥Ts), PP.1 ∉ R.Pg → Bl PP = blockTri (blk2 D.R.r) := fun PP h => dif_neg h
  have hcomap : (GlobalTheory.AdelicScalar.levV R i t P m).subgroupOf (GlobalTheory.Mass.Levels.latLev (Vc D i)) =
      (Subgroup.pi Set.univ Bl).comap φ := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_pi]
    have hxK : (x : GL (Fin (Vc D i).rank) (Lev.EAf D)) ∈ Formalism.L2.DIV.UA D.sp.cm (Vc D i).gram ⊓ Formalism.L2.DIV.St (R.βV i) := by
      rw [← hK]; exact x.2
    subst hP
    constructor
    · intro hx PP _
      have hx' := (mem_lev.1 hx)
      obtain ⟨-, -, hg, hq⟩ := mem_parLev.1 hx'.1
      show redFn (R.βV i) PP.1 x ∈ Bl PP
      by_cases h : PP.1 ∈ R.Pg
      · rw [hBp PP h]
        refine ⟨?_, ?_⟩
        · have := hg PP.1 h
          change redFn (R.βV i) PP.1 x ∈ blockTri (blkOf D.R.r D.R.t) at this
          rwa [blockTri_blkOf_eq hn] at this
        · exact hx'.2 ⟨PP.1, h⟩ (Set.mem_univ _)
      · rw [hBn PP h]
        have hQ : PP.1 ∈ R.Q t := by
          rcases Finset.mem_union.1 PP.2 with h' | h'
          · exact absurd h' h
          · exact h'
        exact hq PP.1 hQ
    · intro hx
      have hx1 : ∀ PP (h : PP ∈ Ts), redFn (R.βV i) PP x ∈ Bl ⟨PP, h⟩ := fun PP h => hx ⟨PP, h⟩ (Set.mem_univ _)
      refine mem_lev.2 ⟨mem_parLev.2 ⟨hxK.1, hxK.2, fun PP hPP => ?_, fun PP hPP => ?_⟩, ?_⟩
      · have := hx1 PP (Finset.mem_union_left _ hPP)
        rw [hBp ⟨PP, Finset.mem_union_left _ hPP⟩ hPP] at this
        show _ ∈ blockTri (blkOf D.R.r D.R.t)
        rw [blockTri_blkOf_eq hn]
        exact this.1
      · have := hx1 PP (Finset.mem_union_right _ hPP)
        by_cases h : PP ∈ R.Pg
        · rw [hBp ⟨PP, Finset.mem_union_right _ hPP⟩ h] at this
          exact this.1
        · rw [hBn ⟨PP, Finset.mem_union_right _ hPP⟩ h] at this
          exact this
      · intro PP _
        have := hx1 PP.1 (Finset.mem_union_left _ PP.2)
        rw [hBp ⟨PP.1, Finset.mem_union_left _ PP.2⟩ PP.2] at this
        exact this.2

  have hidx : (((GlobalTheory.AdelicScalar.levV R i t P m).relIndex (GlobalTheory.Mass.Levels.latLev (Vc D i)) : ℕ) : ℝ) =
      ∏ PP : ↥Ts, (((Bl PP).index : ℕ) : ℝ) := by
    rw [Subgroup.relIndex, hcomap, Subgroup.index_comap_of_surjective _ hφ, GlobalTheory.index_pi_univ_dep, Nat.cast_prod]
  let g : Pl D.host.E → ℝ := fun PP =>
    if h : PP ∈ R.Pg then (Nat.card (GL (Fin (Vc D i).rank) (kP PP)) : ℝ) / ((Nat.card (Hl ⟨PP, h⟩) : ℝ) *
      (Nat.card (GL (Fin D.R.t) (kP PP)) : ℝ) * (Nat.card (kP PP) : ℝ) ^ (D.R.r * D.R.t))
    else (Nat.card (GL (Fin (Vc D i).rank) (kP PP)) : ℝ) / ((Nat.card (GL (Fin D.R.r) (kP PP)) : ℝ) *
      (Nat.card (GL (Fin D.R.t) (kP PP)) : ℝ) * (Nat.card (kP PP) : ℝ) ^ (D.R.r * D.R.t))
  have hloc : ∀ PP : ↥Ts, (((Bl PP).index : ℕ) : ℝ) = g PP.1 := by
    intro PP
    haveI : PP.1.asIdeal.IsMaximal := PP.1.isMaximal
    letI : Field (kP PP.1) := Ideal.Quotient.field _
    have hc := Subgroup.card_mul_index (Bl PP)
    have hpos : (Nat.card (Bl PP) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := Bl PP)).ne'
    have e1 : (((Bl PP).index : ℕ) : ℝ) = (Nat.card (GL (Fin (Vc D i).rank) (kP PP.1)) : ℝ) / (Nat.card (Bl PP) : ℝ) := by
      rw [eq_div_iff hpos, mul_comm]
      exact_mod_cast hc
    rw [e1]
    by_cases h : PP.1 ∈ R.Pg
    · have e2 : Bl PP = parSub (r_le_V i) (Hl ⟨PP.1, h⟩) := hBp PP h
      simp only [g, dif_pos h]
      rw [e2, GlobalTheory.T.card_blockUpperTriangularSubgroupOfTopBlock (kP PP.1) _ _ _ (r_le_V i) hn]
      push_cast; ring
    · have e2 : Bl PP = parSub (r_le_V i) ⊤ := by
        rw [hBn PP h]
        ext x
        simp [mem_parSub]
      simp only [g, dif_neg h]
      rw [e2, GlobalTheory.T.card_blockUpperTriangularSubgroupOfTopBlock (kP PP.1) _ _ _ (r_le_V i) hn, Subgroup.card_top]
      push_cast; ring
  rw [hidx, Finset.prod_congr rfl (fun PP _ => hloc PP), Finset.prod_coe_sort Ts g, hTs, Finset.prod_union hdis]
  congr 1
  · rw [← Finset.prod_attach R.Pg g]
    refine Finset.prod_congr rfl fun PP _ => ?_
    simp only [g, dif_pos PP.2]
  · refine Finset.prod_congr rfl fun PP hPP => ?_
    have h : PP ∉ R.Pg := Finset.disjoint_right.1 hdis hPP
    simp only [g, dif_neg h]
end GlobalTheory.ParIndex
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (i : Fin D.R.m) (t : T) (P : LevelP R.Pg D.R.r ℂ) (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (Hl : ∀ PP : ↥R.Pg, Subgroup (GL (Fin D.R.r) (kP PP.1))) (cl : ∀ PP : ↥R.Pg, Hl PP →* ℂˣ), GlobalTheory.Hk3.Core R F → P = LevelP.ofLocal Hl cl → (((GlobalTheory.AdelicScalar.levV R i t P m).relIndex (GlobalTheory.Mass.Levels.latLev (Vc D i)) : ℕ) : ℝ) = (∏ PP ∈ R.Pg.attach, (Nat.card (GL (Fin (Vc D i).rank) (kP PP.1)) : ℝ) / ((Nat.card (Hl PP) : ℝ) * (Nat.card (GL (Fin D.R.t) (kP PP.1)) : ℝ) * (Nat.card (kP PP.1) : ℝ) ^ (D.R.r * D.R.t))) * ∏ PP ∈ R.Q t, (Nat.card (GL (Fin (Vc D i).rank) (kP PP)) : ℝ) / ((Nat.card (GL (Fin D.R.r) (kP PP)) : ℝ) * (Nat.card (GL (Fin D.R.t) (kP PP)) : ℝ) * (Nat.card (kP PP) : ℝ) ^ (D.R.r * D.R.t)) := by
  first | exact @GlobalTheory.ParIndex.relIndex_levV_latLev | exact GlobalTheory.ParIndex.relIndex_levV_latLev | (intros; apply GlobalTheory.ParIndex.relIndex_levV_latLev <;> assumption)
