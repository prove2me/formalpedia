-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.bwA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:16:50.988512+00:00
-- url     : https://prove2.me/submissions/a1c0a2b3-0d39-4262-bb9f-f53f2199df03

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_df.hex_80.Thm_GlobalTheory_Mem_Col2_TC_StepZero_locW_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_3b.Thm_Formalism_L2_Col_evV_injective
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
include hOk
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (e : ((I.fm l u I.mu0).lat 0).V ≃ₗ[B.LL] ((I.fm l u a).lat 0).V)
    (he : ∀ x, (I.fm l u a).emb 0 (e x) = (I.cols l).e0Tw u a ((I.fm l u I.mu0).emb 0 x)) (w : B.places.Pl) (v : (I.atIn u a).ST)
    (x : ((I.fm l u I.mu0).lat 0).V) : e x ∈ (I.fm l u a).Bw 0 w v ↔ x ∈ (I.fm l u I.mu0).Bw 0 w v := by
  have hval : ∀ x c, (e x).1 (I.eCls0 l u a c) = x.1 c := by
    intro x c
    have h1 := congrFun (he x) (I.eCls0 l u a c)
    apply evV_injective B.fields.emb 1 (lamT (B.hcW u) 0) B.embLL (fr0 B.fields.emb B.embLL (B.R.N 0))
    refine h1.trans ?_
    show (I.fm l u I.mu0).emb 0 x ((I.eCls0 l u a).symm (I.eCls0 l u a c)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hker : ∀ c, ((I.atIn u a).A 0).ker (I.eCls0 l u a c).1 (((I.chIn u a).S 0).rep (I.eCls0 l u a c)) v =
      ((I.atIn u I.mu0).A 0).ker c.1 (((I.chIn u I.mu0).S 0).rep c) v :=
    fun c => congrArg (fun d : DecoSet B.fields.E (B.R.N 0) ((B.primes X).vT u) (B.primes X).vGs => d.1.LshKer v) (rep_eCls0 I hOk l u a c)
  refine locW_iff _ w e _ _ (fun y => ?_) x
  constructor
  · intro h c
    have := h (I.eCls0 l u a c)
    beta_reduce at this ⊢
    rw [hval, hker c] at this
    exact this
  · intro h c'
    obtain ⟨c, rfl⟩ := (I.eCls0 l u a).surjective c'
    show (e y).1 (I.eCls0 l u a c) ∈ _
    beta_reduce
    rw [hval, hker c]
    exact h c
end GlobalTheory.Mem.Col2.TC.StepZero
