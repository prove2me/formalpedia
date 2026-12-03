-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.pY_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:13.817408+00:00
-- url     : https://prove2.me/submissions/db8c6e31-5a63-4c55-9c6f-85e6604be529

import Definitions.hex_8a.hex_fc.Def_Formalism_AdmissibleDesigns_YtTarget
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bd.hex_b8.Thm_Formalism_MainNotions_N_KHf_liftK_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  {e : FractionRing O ≃+* LL} {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {Γ G : Type} [Group Γ] [Group G] (ι : G →* Γ)
  {N : Type} [AddCommGroup N] [Module O N]
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (ρM : Representation O Γ (N × O)) (h2 : ∀ g m, (ρM g m).2 = m.2) (g : G)
    (v : TrV e (MK (O := O) (N × O))) : pY e N (repL e (locRep ρM) ι g v) = pY e N v := by
  have h := liftK_equiv (Representation.trivial O Γ (FractionRing O)) ρM
    (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O N O)
    (fun g m => by
      show algebraMap O (FractionRing O) (ρM g m).2 = algebraMap O (FractionRing O) m.2
      rw [h2]) (ι g) (show MK (O := O) (N × O) from v)
  show e (liftK _ (locRep ρM (ι g) (show MK (O := O) (N × O) from v))) = e (liftK _ (show MK (O := O) (N × O) from v))
  rw [h]
  rfl
end Formalism.MainNotions.N.K.TBa
