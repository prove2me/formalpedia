-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PFormsCl.foForm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:56:41.157507+00:00
-- url     : https://prove2.me/submissions/b3eaa0ac-fc85-457c-99d7-3a400d126fc1

import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Theorems.hex_69.hex_a8.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foForm_adFun
import Theorems.hex_bb.hex_a4.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foForm_val
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PFormsCl
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms MvPolynomial NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T fT : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
variable (S : StepLevel F E σ J T fT bad) (emb : ι → E →+* ℂ)
variable {S emb}
namespace Formalism.MainNotions.G.CmpJ.PFormsCl
theorem _root_.solution {y0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)} {v : Formalism.L2.Forms.Frames (gramC J emb) → ℂ} (hv : FoInv S emb y0 v)
    {lam : ι → DomWeight n} (hV : v ∈ ValC (gramC J emb) lam) : foForm S emb y0 v ∈ AdForms S emb lam :=
  Submodule.mem_inf.2 ⟨foForm_adFun hv, Submodule.mem_pi.2 fun x _ => foForm_val hv hV x⟩
end Formalism.MainNotions.G.CmpJ.PFormsCl
