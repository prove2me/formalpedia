-- Prove2me | solution 2 for GlobalTheory.OneMapRefCompare.nonempty_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:26.399118+00:00
-- url     : https://prove2.me/submissions/51cb1692-8087-4a3f-a443-20fc6f1b95be

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_71.hex_6b.Thm_GlobalTheory_OneMapRefCompare_exists_cover_dict
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_57.hex_3a.Thm_GlobalTheory_LevelEquivCompare_inR
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_Member_exists_iotaOK
import Theorems.hex_d9.hex_35.Thm_GlobalTheory_Survey_CoverPinCounterexample_exists_trivial
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (i : Fin D.R.m)
set_option maxHeartbeats 1000000
namespace GlobalTheory.OneMapRefCompare
theorem _root_.solution (hT : LawsJ T) {c' : Coeff T.Q.l} (hle : T.Q.c.F ≤ c'.F) (jL : D.what₂.LL →+* c'.F) (j : Fin D.R.m) :
    Nonempty (OMDat T.toCore R j Unit fun _ => A.μ0) := by
  have hj := GlobalTheory.LevelEquivCompare.inR j
  have hpos : 1 ≤ (T.Q.Dw ((j : ℕ) + 1)).p + (T.Q.Dw ((j : ℕ) + 1)).q := by
    have := (GlobalTheory.Member.exists_iotaOK D T.Q hT.pins _ hj).2
    omega
  have hV : T.V ((j : ℕ) + 1) (sigB T hle) = Wc D j := hT.spaceW _ hj _ rfl
  obtain ⟨d, -, -, -, h1, h2⟩ := GlobalTheory.Survey.CoverPinCounterexample.exists_trivial (n := (Vc D j).rank) (T.Q.Xo ((j : ℕ) + 1)) c' hpos
    hT.pins.2.1.2 Unit
  obtain ⟨U₂, dict₂, -⟩ := exists_cover_dict T j hle hV hT d (h2 ()).2.1 h1
  exact ⟨{ c' := c', hle := hle, jL := jL, hV := hV, c0' := 0, lev := fun _ => 0, dδ := fun _ => d, Cl' := fun _ => Empty,
           bad := fun _ => 0, Lh := fun _ k => k.elim, La := fun _ k => k.elim, Nc := fun _ k => k.elim,
           gam := fun _ k => k.elim, vol := fun _ => 0, ep := fun _ k => k.elim, B := fun _ _ => 0, epF := fun _ _ => 0,
           io := 0, hw := 0, φ := fun _ _ => 0, w := fun _ k => k.elim, U₂ := fun _ => U₂, dict₂ := fun _ => dict₂,
           xi := fun _ => 1, thAd := fun _ _ _ => 0, Plc := fun _ _ => False }⟩
end GlobalTheory.OneMapRefCompare
