-- Prove2me | solution 1 for GlobalTheory.LiftScalarL.isLiftDataC_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:56:31.615087+00:00
-- url     : https://prove2.me/submissions/88d620b8-1275-4057-8238-ae3d153cc427

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimeToHostCore
import Theorems.hex_2b.hex_f5.Thm_GlobalTheory_LiftScalarL_isConjChars_core
import Theorems.hex_45.hex_ba.Thm_GlobalTheory_LiftScalarL_isLevelVec_core
import Theorems.hex_fd.hex_8d.Thm_GlobalTheory_LiftScalarL_primeToHost_core
import Theorems.hex_c9.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LiftFormsMainTerm_isONBasis_onb
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistedLevelValues_isEmbOverK_base
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_db.hex_21.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_delta_base
import Theorems.hex_1d.hex_3f.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_isLocal_triv
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open GlobalTheory.Survey.LevelVectorSizeBounds GlobalTheory.BaseScalar
open Classical
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {F : Face D A} (h : GlobalTheory.Hk3.Core R F) (hc : D.host.ccK = ⊤) (i : Fin D.R.m) (t : T) :
    IsLiftDataC R F i t (sg0 D A) (RingEquiv.refl ℂ) R.triv (R.toLevCh.mu t ((i : ℕ) + 1)) R.eta
      (fun PP => if PP ∈ R.Pg then (R.chi ((i : ℕ) + 1) PP)⁻¹ else R.xiR t PP) (R.ωP i t) (onb (R.MW i (sg0 D A)))
      (R.vacP i) (R.vP i t) (R.cV i) (R.ioP i) := by
  have hσ : IsEmbOverK D (sg0 D A) (RingEquiv.refl ℂ) := by
    rw [show sg0 D A = D.what₂.embLL from sgAt_mk _ R.hv0]; exact isEmbOverK_base
  exact ⟨h, primeToHost_core R h hc t, hσ, isLocal_triv R, isConjChars_core R h i t, h.thP.ωP i t,
    fun ρ => GlobalTheory.IndefiniteRowSideFullHecke.LiftFormsMainTerm.isONBasis_onb _ ρ _ (h.models.order i ρ), isLevelVec_core R h i t, h.thP.pt_theta i t,
    h.models.cV i, by rw [delta_base R]; exact h.thP.ioP i t⟩
end GlobalTheory.LiftScalarL
