-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.vD_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:39:24.808128+00:00
-- url     : https://prove2.me/submissions/a95ec2a1-48c2-4873-bdbe-9a8a3eb6d39c

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_63.hex_4e.Thm_Formalism_MainNotions_N_KLat_rho2_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {X' d : Type} [Fintype d] [DecidableEq d] {R' : Subalgebra O (X' → Matrix d d (FractionRing O))}
  {Tc : Type} [CommRing Tc] [Algebra Tc R']
  {Ek Ω : Type} [Field Ek] [Field Ω] [Algebra Ek Ω]
  (r : (Ω ≃ₐ[Ek] Ω) →* R') (χ : (Ω ≃ₐ[Ek] Ω) →* Tcˣ) {t : ℕ} (bl : d → Fin (t + 1))
  (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O)
  (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (Aw : ℕ → ValuationSubring Ω)
variable (hK : ContinuousMul (FractionRing O)) (hε : Continuous fun g => ((ε g : Oˣ) : O))
    (hM : ∀ a b, Continuous fun g => M0 r χ bl ρk g a b)
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (w : ℕ) (g : decs Ek Aw w) (y : {a // bl a = 0} → O) :
    vD r χ bl ρk ε Aw hK hε hM w (rho2 r χ bl ρk ε g y) =
      (Dat r χ bl ρk ε Aw hK hε hM w).ρTl' g (vD r χ bl ρk ε Aw hK hε hM w y) := by
  apply Subtype.ext
  funext a
  change algebraMap O (FractionRing O) (rho2 r χ bl ρk ε (g : Ω ≃ₐ[Ek] Ω) y a) =
    (repV' (epsW ε Aw w) (Mw r χ bl ρk Aw w) g (fun b => algebraMap O (FractionRing O) (y b))) a
  rw [repV'_apply, matK_mulVec_alg, rho2_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
  try rfl
end Formalism.MainNotions.N.KLat
