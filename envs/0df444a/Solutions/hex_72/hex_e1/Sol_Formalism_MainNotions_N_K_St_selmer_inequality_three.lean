-- Prove2me | solution 1 for Formalism.MainNotions.N.K.St.selmer_inequality_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:27.685706+00:00
-- url     : https://prove2.me/submissions/02a78885-5b25-400a-b7e9-f4e83fa678be

import Definitions.hex_ce.hex_ed.Def_Formalism_AdmissibleDesigns_TheoremFromNormalizedOpen
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Definitions.hex_fb.hex_aa.Def_Formalism_AdmissibleDesigns_TheoremFromNormalizedOpenThree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_6d.Thm_Formalism_MainNotions_N_KLift_ideal_finite
import Theorems.hex_89.hex_55.Thm_Formalism_MainNotions_N_KLift_ideal_free
import Theorems.hex_0e.hex_43.Thm_Formalism_MainNotions_N_KLift_kappaL_inj
import Theorems.hex_06.hex_4e.Thm_Formalism_MainNotions_N_KLift_kappaL_mul
import Theorems.hex_13.hex_95.Thm_Formalism_MainNotions_N_KLift_latM_finite
import Theorems.hex_57.hex_99.Thm_Formalism_MainNotions_N_KLift_latM_free
import Theorems.hex_c7.hex_71.Thm_Formalism_MainNotions_N_KLift_leftId_finite
import Theorems.hex_db.hex_3a.Thm_Formalism_MainNotions_N_KLift_leftId_free
import Theorems.hex_a3.hex_22.Thm_Formalism_MainNotions_N_KLift_liftCol_evE_Dd__a322aa
import Theorems.hex_94.hex_de.Thm_Formalism_MainNotions_N_KLift_liftCol_eve_Dd
import Theorems.hex_3e.hex_c1.Thm_Formalism_MainNotions_N_K_St_hevES
import Theorems.hex_0b.hex_6a.Thm_Formalism_MainNotions_N_K_St_selmer_inequality_two
import Theorems.hex_71.hex_e5.Thm_Formalism_MainNotions_N_K_Topo_finite_RD
import Theorems.hex_0c.hex_9d.Thm_Formalism_MainNotions_N_K_tensor_lattice_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
namespace Formalism.MainNotions.N.K.St
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.RepresentationBoundsCohomology.SF
attribute [local instance 2000] Topo.fracTopology Topo.rTopology
section Open
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
  (hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
  (hT : Dd.Top (D.nd.T i) (RepresentationBoundsCohomology.one_le_letterBlockLength D.R))
  (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))).rank = 1)
  (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
private theorem plugOpen2_of_plugOpen3_selfGood (hLift : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e') (hG : K.SelfGood i)
    (hO : SelmerInequalityThree i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow cB) :
    SelmerInequalityTwo i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow e' cB := by
  obtain ⟨⟨-, -, hiLeq, -, -, hiL, -, -, hspL, -⟩, -, hevs, -, hEs, -⟩ :=
    Formalism.MainNotions.N.K.tensor_lattice_facts (Dd := Dd) (hT := hT) (hrk := hrk) (ε := epsU D.nd i)
  haveI := Formalism.MainNotions.N.K.Topo.finite_RD (hD := hD)
  haveI := Formalism.MainNotions.N.KLift.leftId_finite (i := i) (Dd := Dd) Dd.e₁
  haveI := Formalism.MainNotions.N.KLift.leftId_free (i := i) (Dd := Dd) Dd.e₁
  haveI := Formalism.MainNotions.N.KLift.leftId_finite (i := i) (Dd := Dd) Dd.E
  haveI := Formalism.MainNotions.N.KLift.leftId_free (i := i) (Dd := Dd) Dd.E
  haveI := Formalism.MainNotions.N.KLift.ideal_finite (i := i) Dd.δO
  haveI := Formalism.MainNotions.N.KLift.ideal_free (i := i) Dd.δO
  haveI := Formalism.MainNotions.N.KLift.latM_finite (D.nd.O i) _ (Dd.ρk 0).toRingHom
  haveI := Formalism.MainNotions.N.KLift.latM_free (D.nd.O i) _ (Dd.ρk 0).toRingHom
  have hL1 := Formalism.MainNotions.N.KLift.liftCol_eve_Dd (eR := e') (hA := hLift) (hG := hG) (hC := hc) (hD := hD)
    (κ := Formalism.MainNotions.N.KLift.kappaL i Dd Dd.e₁) (hκ := Formalism.MainNotions.N.KLift.kappaL_inj i Dd Dd.e₁)
    (hκa := Formalism.MainNotions.N.KLift.kappaL_mul i Dd Dd.e₁) (ince := incl (D.nd.O i) Dd.e₁) (v₁ := v1S i Dd hT hrk)
    (eve := eveS i Dd hT hrk) (heve := fun a => rfl) (hevs := hevs)
    (iL := iLM (D.nd.O i) _ (Dd.ρk 0).toRingHom) (hiL := hiL) (hiLeq := hiLeq)
    (hspL := fun v => by
      obtain ⟨c, hc0, m, hm⟩ := hspL v
      exact ⟨c, hc0, m, hm⟩)
  have hL2 := Formalism.MainNotions.N.KLift.liftCol_evE_Dd (eR := e') (hA := hLift) (hG := hG) (hC := hc) (hD := hD)
    (δO := Dd.δO) (κ := Formalism.MainNotions.N.KLift.kappaL i Dd Dd.E) (hκ := Formalism.MainNotions.N.KLift.kappaL_inj i Dd Dd.E)
    (hκa := Formalism.MainNotions.N.KLift.kappaL_mul i Dd Dd.E) (evE := evES i Dd hT) (hevE := hevES i Dd hT)
    (hevs := hEs)
  obtain ⟨κ, κz, u, uz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hO
  exact ⟨κ, κz, u, uz, h1, h2, fun l => hL1 l, fun l => hL2 l, h3, h4, h5, h6, h7, h8, h9, h10⟩
end Open
section Final
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i)
end Final
end Formalism.MainNotions.N.K.St
end
end

set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.St
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.RepresentationBoundsCohomology.SF
attribute [local instance 2000] Topo.fracTopology Topo.rTopology
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
  (hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
  (hT : Dd.Top (D.nd.T i) (RepresentationBoundsCohomology.one_le_letterBlockLength D.R))
  (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))).rank = 1)
  (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
namespace Formalism.MainNotions.N.K.St
theorem _root_.solution [IsNoetherian Dd.R' Dd.R']
    [∀ x', IsScalarTower Dd.T' Dd.R' (EvalSp (D.nd.O i) (Fin D.R.nV) Dd.R' x')]
    [∀ k, IsScalarTower Dd.T' Dd.R' (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
    [∀ k, IsScalarTower (D.nd.O i) Dd.R' (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
    (hN : RepresentationBoundsCohomology.NormAt D.nd r ρ π)
    (hP : Formalism.RepresentationBoundsCohomology.ringDataObjects.PrimHyp (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (RepresentationBoundsCohomology.blk D.R) (chiU D.nd i 1) (epsU D.nd i))
    (u0 : ℤ_[D.nd.l i]ˣ)
    (hcyc : ((cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) g0 : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) =
      1 + (D.nd.l i : ℤ_[D.nd.l i]) ^ D.nd.s0 i * (u0 : ℤ_[D.nd.l i]))
    (hK : ∀ [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
          [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [TopologicalSpace Dd.R']
          [IsTopologicalAddGroup Dd.R'] [ContinuousConstSMul (D.nd.O i) Dd.R'] [ContinuousMul Dd.R'],
          RealDisplayAllK (D.nd.l i) (D.nd.O i) (D.nd.X i) Dd.X' (D.nd.Z i : Set (D.nd.X i)) Dd.p (Fin D.R.nV)
            Dd.R' Dd.T' D.host.E D.nd.Om Dd.r Dd.χ Dd.E Dd.e₁ D.R.t (RepresentationBoundsCohomology.one_le_letterBlockLength D.R) (RepresentationBoundsCohomology.blk D.R) Dd.ρk Dd.δO
            (epsU D.nd i) g0 (Module.length (D.nd.O i) (D.nd.O i ⧸ ccAt (D.nd.T i) (D.nd.Z i) π)))
    (hg6 : TruncatedSeriesCountingIdentities.admG6 i r) (hLift : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e') (hG : K.SelfGood i)
    (hO : SelmerInequalityThree i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow cB) :
    SelmerLengthInequality i ρ π dc lenRow e' cB :=
  selmer_inequality_two i r ρ π dc g0 eB e₁ s Dd hD hc hT hrk lenRow e' cB hN hP u0 hcyc hK hg6
    (plugOpen2_of_plugOpen3_selfGood (hLift := hLift) (hG := hG) (hO := hO))
end Formalism.MainNotions.N.K.St
