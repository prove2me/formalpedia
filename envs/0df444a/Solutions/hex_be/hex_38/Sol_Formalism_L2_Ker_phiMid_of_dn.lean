-- Prove2me | solution 1 for Formalism.L2.Ker.phiMid_of_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:37:58.971129+00:00
-- url     : https://prove2.me/submissions/a3fe5d76-7d89-46ea-ae74-86a3b70e48dc

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_6e.hex_f3.Thm_Formalism_L2_Ker_isUp_facts
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {a b : ℕ} {SG' : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Ker
theorem _root_.solution {d e : Deco E a ST SG} {d' : Deco E b ST SG'} (he : e.Ok) (hd : d.Ok) {P : ST} (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) (h : Deco.IsUp P q e d) {x : HomE E a b} (hx : PhiCond e d' x) :
    PhiMid P q d d' x := by
  obtain ⟨u1, u2, u3⟩ := isUp_facts he hP hq hq2 h
  refine ⟨fun Q hQ y hy => ?_, fun y hy h0 => ?_, fun y hy => ?_⟩
  · have := hx Q y (by rw [← (u3 Q hQ).1]; exact hy)
    rw [← (u3 Q hQ).2] at this
    exact this
  · exact (hx P y ((u1 y).2 ⟨hy, h0⟩)).1
  · have hqy : q • y ∈ e.at P.1 := (u1 _).2 ⟨Submodule.smul_mem _ q hy, by
      rw [hd.f_smul P q y hy, Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul]⟩
    have := (hx P _ hqy).2
    rw [LinearMap.map_smul_of_tower] at this
    rw [this, u2 y hy]
end Formalism.L2.Ker
