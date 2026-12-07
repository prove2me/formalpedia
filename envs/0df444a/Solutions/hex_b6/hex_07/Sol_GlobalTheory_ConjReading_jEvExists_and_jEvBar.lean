-- Prove2me | solution 1 for GlobalTheory.ConjReading.jEvExists_and_jEvBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:45.319772+00:00
-- url     : https://prove2.me/submissions/7d4a56ff-129c-4c23-992d-cefe74b10ac1

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_67.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JEvExistsAndJEvBar
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JEvExistsAndJEvBar
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b5.hex_f1.Thm_GlobalTheory_CoverHalf_primes_eq_of_halfIs
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_CuspValues_jEvExists_and_jEvBar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ConjReading
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0))
private theorem tieIn_of_fwTie' (fw : FWTie T R κ v₀) : TieIn T R κ v₀ where
  laws := fw.laws
  alg := fw.alg_eq
  kap := fw.kap
  hv₀ := fw.hv₀
  chiR := fw.chiR
  x0 i σ hσ := fw.x0 i σ hσ
private theorem pb_eq_of_omPins (hL : R.toLevCh.Is A.μ0) (fw : FWTie T R κ v₀) (i : Fin D.R.m)
    (hOi : OMPins T R κ v₀ O i) : T.pb = R.C.P.pb :=
  GlobalTheory.CoverHalf.primes_eq_of_halfIs T.toCore R fw.laws.toLawsM hL (hOi.2.tuple ()).half
private theorem jEvExists_and_jEvBar_of_isEmpty (hm : IsEmpty (Fin D.R.m)) : JEvExists T R κ v₀ ∧ JEvBar T R κ := by
  constructor
  · intro i
    exact hm.elim i
  · intro i
    exact hm.elim i
end GlobalTheory.ConjReading
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjReading
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0))
namespace GlobalTheory.ConjReading
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) (hM : R.IsModels) (fw : FWTie T R κ v₀)
    (hO : ∀ i, OMPins T R κ v₀ O i) : JEvExists T R κ v₀ ∧ JEvBar T R κ := by
  rcases isEmpty_or_nonempty (Fin D.R.m) with hm | hne
  · exact jEvExists_and_jEvBar_of_isEmpty T R κ v₀ hm
  · obtain ⟨i⟩ := hne
    have htie := tieIn_of_fwTie' T R κ v₀ fw
    have hpb := pb_eq_of_omPins T R κ v₀ O hL fw i (hO i)
    exact GlobalTheory.CuspValues.jEvExists_and_jEvBar _ _ _ _ _ T R κ v₀ hL hM htie hpb
end GlobalTheory.ConjReading
