-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListProductMass_proof_daec4b32ad5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:58.79992+00:00
-- url     : https://prove2.me/submissions/39ddbcc0-5b6d-4062-8903-5ca66a741ad1

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Definitions.hex_73.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
import Definitions.hex_2e.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListProductMass
import Theorems.hex_5c.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_ca2572a82031
import Theorems.hex_5b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_add_neg_9af051e3d77d
import Theorems.hex_aa.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_congr___5301f758d780
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd maMeasureMono maMeasure_thm massIndep mIntegrableCont
  pot_contDiffAt_two)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace ListProductMass
theorem _root_.solution : ListProductMass.Statement := by
  intro D X _ _ _ A R Om C₁ th u hT
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hNull := (DivisorNull.proof A R).2
  let T : Fin D → LocPot X := fun i => potForm (th i) (u i)
  let Q : Fin D → LocPot X := fun i => Om.pot + (th i).rsmul (-1)
  have hTpot : ∀ i, IsPotential A (T i) := fun i =>
    isPotentialAdd A _ _ (hT i).1.th_pot (isPotential_ofFun A _ (hT i).2)
  have hTpsh : ∀ i, IsPsh A (T i) := fun i => isPsh_of_formNonneg hNull (hTpot i) (hT i).1.nonneg
  have hQpot : ∀ i, IsPotential A (Q i) := fun i =>
    isPotentialAdd A _ _ Om.isPot (isPotentialRsmul A _ _ (hT i).1.th_pot)
  have hQpsh : ∀ i, IsPsh A (Q i) := fun i => isPsh_add_neg Om.isPot (hT i).1.th_pot (hT i).1.th_le
  have hSpot : ∀ i, IsPotential A (T i + Q i) := fun i => isPotentialAdd A _ _ (hTpot i) (hQpot i)
  have hSpsh : ∀ i, IsPsh A (T i + Q i) := fun i =>
    isPshAdd A _ _ (hTpot i) (hQpot i) (hTpsh i) (hQpsh i)
  have hmono := maMeasureMono A T Q hTpot hTpsh hQpot hQpsh
  obtain ⟨_, hT'⟩ := maMeasure_thm A T hTpot hTpsh
  obtain ⟨hfinS, hS'⟩ := maMeasure_thm A (fun i => T i + Q i) hSpot hSpsh
  have e1 : mInt A T (fun _ => 1) = (maMeasure A T).real Set.univ := by
    rw [(hT' _ measurable_const).2 (mIntegrableCont A T hTpot _ continuous_const), integral_const,
      smul_eq_mul, mul_one]
  have e2 : mInt A (fun i => T i + Q i) (fun _ => 1) =
      (maMeasure A (fun i => T i + Q i)).real Set.univ := by
    rw [(hS' _ measurable_const).2 (mIntegrableCont A _ hSpot _ continuous_const), integral_const,
      smul_eq_mul, mul_one]
  have e3 : mInt A (fun i => T i + Q i) (fun _ => 1) =
      mInt A (fun i => Om.pot + LocPot.ofFun (u i)) (fun _ => 1) := by
    refine mInt_congr_φ A (fun i => ?_) _
    funext x y
    show (th i).φ x y + u i y + (Om.pot.φ x y + -1 * (th i).φ x y) = Om.pot.φ x y + u i y
    ring
  have e4 : mInt A (fun i => Om.pot + LocPot.ofFun (u i)) (fun _ => 1) = Om.vol :=
    massIndep A (fun _ => Om.pot) u (fun _ => Om.isPot) (fun i => (hT i).2)
  have hle : (maMeasure A T).real Set.univ ≤ (maMeasure A (fun i => T i + Q i)).real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 hmono Set.univ)
  change mInt A T (fun _ => 1) ≤ Om.vol
  rw [e1, ← e4, ← e3, e2]
  exact hle
end ListProductMass
end GroundTheory.Heights₂.Heights.AnalyticLimit
