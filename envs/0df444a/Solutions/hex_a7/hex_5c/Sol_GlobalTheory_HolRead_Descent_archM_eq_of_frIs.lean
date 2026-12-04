-- Prove2me | solution 1 for GlobalTheory.HolRead.Descent.archM_eq_of_frIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:54.126214+00:00
-- url     : https://prove2.me/submissions/b19ecd53-55c1-4ff4-9be7-13699dad1d55

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondenceStatement
import Definitions.hex_ec.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicExpansionInDictionary
import Theorems.hex_5f.hex_3e.Thm_GlobalTheory_HolRead_Descent_isUnit_of_negFirst
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Descent
namespace GlobalTheory.HolRead.Descent
theorem _root_.solution {D : D7} {θ : InfFam D} {V : HSp D} {r : ℕ} {hr : V.rank = r} {X : Data D.host.E r}
    {x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} (hM : ModelOf V hr X) (hx : NegFirst V X.p0 x)
    {u u' : GA D V} {y : Frame X.Ψ r} (h : FrIs θ V hr X x u y) (h' : FrIs θ V hr X x u' y) (ρ : D.what₂.Tau) :
    archM V (θ ρ) u = archM V (θ ρ) u' := by
  have e := (h ρ ⟨tauE D ρ, (hM.1 _).2 ⟨ρ, rfl⟩⟩ rfl).symm.trans (h' ρ ⟨tauE D ρ, (hM.1 _).2 ⟨ρ, rfl⟩⟩ rfl)
  exact (isUnit_of_negFirst hx ρ).mul_right_cancel ((Matrix.reindex _ _).injective e)
end GlobalTheory.HolRead.Descent
