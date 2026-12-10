-- Prove2me | solution 1 for Formalism.L2.Ker.phiStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:59.575864+00:00
-- url     : https://prove2.me/submissions/2a08b936-0344-49a0-b62e-ac1e9d6f2308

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
import Theorems.hex_f0.hex_66.Thm_Formalism_L2_Ker_phiT_pos
import Theorems.hex_6b.hex_21.Thm_Formalism_L2_Ker_phiT_neg
import Theorems.hex_44.hex_aa.Thm_Formalism_L2_Ker_phiMid_of_up
import Theorems.hex_be.hex_38.Thm_Formalism_L2_Ker_phiMid_of_dn
import Theorems.hex_85.hex_f2.Thm_Formalism_L2_Ker_dn_unique
import Theorems.hex_d0.hex_53.Thm_Formalism_L2_Ker_dn_exists
import Theorems.hex_63.hex_7c.Thm_Formalism_L2_Ker_up_unique
import Theorems.hex_23.hex_68.Thm_Formalism_L2_Ker_up_exists
import Theorems.hex_10.hex_75.Thm_Formalism_L2_Ker_mem_upFin
import Theorems.hex_89.hex_2b.Thm_Formalism_L2_Ker_mem_dnFin
import Theorems.hex_3a.hex_70.Thm_Formalism_L2_Col_DecoSet_dnSet_finite
import Theorems.hex_5a.hex_72.Thm_Formalism_L2_Col_DecoSet_upSet_finite
import Theorems.hex_60.hex_9e.Thm_Formalism_L2_Col_Deco_IsDn_isUp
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
theorem _root_.solution (K : Type) [Field K] {P : ST} {q : 𝓞 E} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) (hq : q ∈ P.1.asIdeal)
    (hq2 : q ∉ P.1.asIdeal ^ 2) (d : DecoSet E a ST SG) (d' : DecoSet E b ST SG') : PhiStep K P q hP.ne d d' := by
  classical
  intro x
  by_cases hC : PhiMid P q d.1 d'.1 x
  · obtain ⟨e', he', hu, hx'⟩ := up_exists d.2 d'.2 hP' hq hq2 hC
    obtain ⟨e, he, hdn, hx⟩ := dn_exists d.2 d'.2 hP hq hC
    have hL : ∑ e' ∈ (DecoSet.upSet_finite d' P q).toFinset, phiT K d.1 e'.1 x = 1 := by
      rw [Finset.sum_eq_single_of_mem (⟨e', he'⟩ : DecoSet E b ST SG') ((mem_upFin d' ⟨e', he'⟩ P q).2 hu) (fun e2 h2 hne =>
        phiT_neg K fun hx2 => hne (Subtype.ext (up_unique d.2 d'.2 hP' hq hq2 ((mem_upFin d' e2 P q).1 h2) hu hx2 hx')))]
      exact phiT_pos K hx'
    have hR : ∑ e ∈ (DecoSet.dnSet_finite d P hP.ne q).toFinset, phiT K e.1 d'.1 x = 1 := by
      rw [Finset.sum_eq_single_of_mem (⟨e, he⟩ : DecoSet E a ST SG) ((mem_dnFin d ⟨e, he⟩ P hP.ne q).2 hdn) (fun e2 h2 hne =>
        phiT_neg K fun hx2 => hne (Subtype.ext (dn_unique e2.2 he ((mem_dnFin d e2 P hP.ne q).1 h2) hdn hx2 hx)))]
      exact phiT_pos K hx
    rw [hL, hR]
  · rw [Finset.sum_eq_zero fun e' h' => phiT_neg K fun hx => hC (phiMid_of_up d'.2 hP' hq hq2 ((mem_upFin d' e' P q).1 h') hx),
      Finset.sum_eq_zero fun e h' => phiT_neg K fun hx => hC (phiMid_of_dn e.2 d.2 hP hq hq2
        (Deco.IsDn.isUp e.2 d.2 hP hq hq2 ((mem_dnFin d e P hP.ne q).1 h')) hx)]
end Formalism.L2.Ker
