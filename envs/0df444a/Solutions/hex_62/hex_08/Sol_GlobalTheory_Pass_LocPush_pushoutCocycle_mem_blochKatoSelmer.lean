-- Prove2me | solution 1 for GlobalTheory.Pass.LocPush.pushoutCocycle_mem_blochKatoSelmer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:43:57.168132+00:00
-- url     : https://prove2.me/submissions/8430a924-bd95-4488-bfb6-b4cb68f1f356

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts
import Theorems.hex_fb.hex_b7.Thm_GlobalTheory_Pass_LocPush_cocY_val
import Theorems.hex_4a.hex_c0.Thm_GlobalTheory_Pass_LocPush_sum_crys
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_d6.Thm_GlobalTheory_Pass_FinDesc_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocPush
open GlobalTheory.Pass.LocDirect
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
variable (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
  (E : Fin a → Fin D.R.nV → KK D.nd i)
  (hE : ∀ γ : GE D.nd, (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (E j) - E j) ∈ Y)
namespace GlobalTheory.Pass.LocPush
theorem _root_.solution (hAdm : FontaineAtPlacesOverL (D := D)) (K' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).Kw.1 ≤ K'.1)
    (hN : (GKin h).Normal) (hF : (GKin h).FiniteIndex)
    (hS : ∀ (g : ↥(GK (D.nbr i w hw).Kw)) (c : ↥(K0 K')), ∃ c' : ↥(K0 K'),
      ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw).actB g (algebraMap ↥(K0 K') (D.loc (D.nd.l i)).R.B c) =
        algebraMap ↥(K0 K') (D.loc (D.nd.l i)).R.B c')
    (hpot : ∀ j, (pc (D.loc (D.nd.l i)) h hN hF hS).IsPotCrys (matRep (fam i w hw r (x j)))) :
    cocY i w hw r x hc Y hst E hE ∈ finiteCocycles (Br.PD D.loc D.nbr i w hw) (Xgrep i w hw r x hc Y hst).ρ := by
  haveI := isTopRing i w hw
  have hF' := hAdm (D.nd.l i) K' (D.nbr i w hw).LL
  exact GlobalTheory.Pass.FinDesc.main (D.nd.l i) (D.loc (D.nd.l i)) (D.nbr i w hw).Kw K' (D.nbr i w hw).LL h hN hF
    (fun A₀ A₁ A₂ ι π h1 h2 h3 h4 h5 hA =>
      ⟨((hF'.1 A₀ A₁ A₂ ι π h1 h2 h3 h4 h5).1 hA).1, ((hF'.1 A₀ A₁ A₂ ι π h1 h2 h3 h4 h5).1 hA).2.1⟩)
    (GRep.sum (Qp := ℚ_[D.nd.l i]) (O := Br.OLL D.nbr i w hw) (fun j : Fin a => fam i w hw r (x j))
      (fun j v => (hc j).matrix_mulVec continuous_const) id)
    (Xgrep i w hw r x hc Y hst) (XV i w hw Y).subtype (XV i w hw Y).injective_subtype (fun g v => rfl)
    (sum_crys i w hw r x hc hAdm K' h hN hF hS hpot) (toLLv i w hw E) (cocY i w hw r x hc Y hst E hE)
    (cocY_val i w hw r x hc Y hst E hE)
end GlobalTheory.Pass.LocPush
