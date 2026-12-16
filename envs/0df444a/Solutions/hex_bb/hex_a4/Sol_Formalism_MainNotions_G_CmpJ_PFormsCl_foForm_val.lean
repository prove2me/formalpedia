-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PFormsCl.foForm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:38:01.603074+00:00
-- url     : https://prove2.me/submissions/e3254c05-edca-44f0-a100-fe7fdfc868ef

import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Theorems.hex_1d.hex_e7.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foValC_tr
import Theorems.hex_60.hex_5a.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foForm_eq
import Theorems.hex_36.hex_49.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foForm_off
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
    {lam : ι → DomWeight n} (hV : v ∈ ValC (gramC J emb) lam) (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) :
    foForm S emb y0 v x ∈ ValC (gramC J emb) lam := by
  by_cases hx : ∃ γ1 : GL (Fin n) E, γ1 ∈ UJ (σ : E →+* E) J ∧ ∃ κ1 : S.U,
      x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ1 * y0.1 * κ1.1
  · obtain ⟨γ1, hγ1, κ1, hx1⟩ := hx
    have e : foForm S emb y0 v x = (S.chi κ1 : ℂ) • fun y => v (foTr (atInf emb (γ1⁻¹).1) (foInf_unit emb γ1⁻¹) y) := by
      funext y
      rw [foForm_eq hv hγ1 hx1 y]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (foValC_tr lam _ _ hV)
  · rw [foForm_off hx]
    exact Submodule.zero_mem _
end Formalism.MainNotions.G.CmpJ.PFormsCl
