-- Prove2me | solution 1 for GlobalTheory.HeckeCompare.heckeKer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:58:43.236192+00:00
-- url     : https://prove2.me/submissions/de474b75-0588-4467-9fb0-d7dcdb14fbe6

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_HeckeIsogenyKernels
import Definitions.hex_11.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NatCastMemConj
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfProper
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_1c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LambdaBundleIsoOfPrimeToPWeilPairings
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAV
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Theorems.hex_a8.hex_ca.Thm_GlobalTheory_HeckeCompare_splitPrime_iff
import Theorems.hex_55.hex_55.Thm_GlobalTheory_HeckeCompare_isAct_ptAct
import Theorems.hex_f0.hex_86.Thm_GlobalTheory_HeckeCompare_kerSet_eq
import Theorems.hex_73.hex_56.Thm_GlobalTheory_HeckeCompare_tate_facts
import Theorems.hex_7a.hex_72.Thm_GlobalTheory_HeckeCompare_weil_sq
import Theorems.hex_af.hex_8b.Thm_GlobalTheory_HeckeCompare_card_tors
import Theorems.hex_cb.hex_f0.Thm_GlobalTheory_HeckeCompare_card_inter_tors
import Theorems.hex_1c.hex_03.Thm_GlobalTheory_HeckeCompare_exists_heckeKer_of_datum
import Theorems.hex_af.hex_20.Thm_GlobalTheory_HeckeCompare_card_eq_tors_mul
import Theorems.hex_33.hex_52.Thm_GlobalTheory_HeckeCompare_eq_kerSet
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeCompare
open GlobalTheory.IndefiniteRowSideFullHecke.HeckeIsogenyKernels GlobalTheory.HeckePoint GlobalTheory.CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {B : Type} [CommRing B] {b : Base l B} {k : Type} [Field k] {s : Sp k ⟶ Sp B}
variable [IsAlgClosed k] [CharZero k] (hL : Out.Laws) (o : Obj D l b s) {p : ℕ} {P : Ideal (𝓞 E)}
include hL
namespace GlobalTheory.HeckeCompare
theorem _root_.solution (h : IsSplitPrimeOff l p P) (i : ℕ) (C : Subgroup (Pts o.t)) :
    o.t.HeckeKer (𝟙_ _) D P p i C ↔
      ∃ C₀, IsHeckeDatum o.t P i C₀ ∧ (C : Set (Pts o.t)) = heckeKernel o.t p P C₀ := by
  constructor
  · rintro ⟨c₁, -, c₃, c₄, c₅, c₆⟩
    obtain ⟨hP, hco, hp, hpP, -⟩ := (splitPrime_iff l p P).1 h
    obtain ⟨⟨I⟩, hu, hc⟩ := tate_facts hL o
    have hpos := pow_pos hp.pos (2 * (Module.finrank ℚ E / 2 * (D.p + D.q)))
    have hf : Finite {x : Pts o.t // x ^ p = 1} := Nat.finite_of_card_ne_zero (by rw [hc p hp.pos]; exact hpos.ne')
    obtain ⟨d₁, d₂, e⟩ := eq_kerSet I hu (isAct_ptAct _ _) hco hp.pos hpP hf C c₁ c₃
      (fun x hx y hy => (weil_sq _ _ _ _).2 (c₄ x hx y hy)) (c₅.trans (hc p hp.pos).symm)
    have hm := card_eq_tors_mul C p
    rw [card_tors, card_inter_tors, hc p hp.pos] at c₆
    rw [c₅] at hm
    have h₀ := mul_ne_zero_iff.1 (hm ▸ hpos.ne')
    exact ⟨_, ⟨d₁, d₂, Nat.finite_of_card_ne_zero h₀.2, mul_left_cancel₀ h₀.1 (hm.symm.trans c₆)⟩,
      e.trans (kerSet_eq _ _ _ _)⟩
  · rintro ⟨C₀, h₀, e⟩
    obtain ⟨C', e', h'⟩ := exists_heckeKer_of_datum hL o h h₀
    rwa [SetLike.coe_injective (e.trans e'.symm)]
end GlobalTheory.HeckeCompare
