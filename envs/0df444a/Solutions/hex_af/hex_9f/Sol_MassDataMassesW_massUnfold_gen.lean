-- Prove2me | solution 1 for MassDataMassesW.massUnfold_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:10.289024+00:00
-- url     : https://prove2.me/submissions/fc48b1d1-7c0b-4ca2-9a42-bed858565ce4

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Theorems.hex_d1.hex_69.Thm_MassDataMassesW_prjF_map_ratOf
import Theorems.hex_92.hex_ea.Thm_MassDataMassesW_prjF_inj
import Theorems.hex_42.hex_0f.Thm_MassDataMassesW_continuous_prjF
import Theorems.hex_e5.hex_c5.Thm_MassDataMassesW_measure_prjF_preimage
import Theorems.hex_73.hex_52.Thm_MassDataMassesW_Abs_meas_smul_set
import Theorems.hex_eb.hex_0a.Thm_MassDataMassesW_Abs_unfold_mass
import Theorems.hex_c3.hex_53.Thm_PI_VolSemiDirect_W_Lc_tensor_adele_topology_holds
import Theorems.hex_f3.hex_ef.Thm_PI_VolSemiDirect_W_discHA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
variable [FiniteDimensional F E]
namespace MassDataMassesW
theorem _root_.solution [NumberField E] (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (M : MeasW σ J P)
    (hM : M.IsTextNorm) (U : Subgroup (Hsub (Af F) σ J P)) (hU : MeasurableSet (U : Set (Hsub (Af F) σ J P)))
    (hfin : Formalism.L2.SG.TypedSets.MassFinite (G := ↥(Hsub (Af F) σ J P)) ((HFinIn (Af F) σ J : Subgroup (HA (Af F) σ J)).subgroupOf (Hsub (Af F) σ J P)) U)
    (𝓕 : Set (Hsub (AF F) σ J P)) (h𝓕 : IsFundamentalDomain (ratOf (K := Hsub (AF F) σ J P)) 𝓕 M.μH) :
    M.μH 𝓕 = M.μHinf univ * M.μHf U *
      ENNReal.ofReal (Formalism.L2.SG.TypedSets.massCl (G := ↥(Hsub (Af F) σ J P)) ((HFinIn (Af F) σ J : Subgroup (HA (Af F) σ J)).subgroupOf (Hsub (Af F) σ J P)) U) := by
  haveI : Countable (HFinIn (AF F) σ J) :=
    ((PI.VolSemiDirect.W.discHA_of PI.VolSemiDirect.W.Lc.tensor_adele_topology_holds) F E σ hCM n J hJ).1
  haveI : Countable (ratOf (K := Hsub (AF F) σ J P)) := by
    let f : ratOf (K := Hsub (AF F) σ J P) → HFinIn (AF F) σ J := fun x =>
      ⟨((x : Hsub (AF F) σ J P) : HA (AF F) σ J), Subgroup.mem_comap.1 x.2⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      have e := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext e)
    exact hinj.countable
  haveI := hM.1
  haveI := hM.2.2.1
  exact Abs.unfold_mass h𝓕 (prjF σ J P) (continuous_prjF σ J P).measurable _ U (prjF_map_ratOf σ J P)
    (prjF_inj σ J P) hU hfin _ (fun x => by
      rw [measure_prjF_preimage σ J P M hM _ (Abs.meas_smul_set hU x), measure_smul])
end MassDataMassesW
