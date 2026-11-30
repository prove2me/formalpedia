-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId____2ec344fb8aa4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:55:30.679226+00:00
-- url     : https://prove2.me/submissions/fab67a32-dbc9-489d-b9b4-76c6af85f333

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_40.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_KWP_exists_gamma_pi0_eq_pi0_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_f2.Thm_Formalism_MainNotions_UnusedSlot80_KL_transport
import Theorems.hex_85.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_prod_mem
import Theorems.hex_8f.hex_78.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__A_letE_d51e2b292398
import Theorems.hex_32.hex_fb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_letE_65c677a1d848
import Theorems.hex_ee.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_mem_100ebd311871


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
open Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution [IsDomain O] [NeZero n] (hR : RingP W) (hS : PsStable W) {a : ZMod n} {e : ℕ}
    {α : ℕ → ℤ} {f : W.EE} (hf : InIdπ W a e α f) : InIdπ W a e α (W.γE W.gam f) := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨z, hz, hγπ⟩ := exists_gamma_pi0_eq_pi0_mul W hR
  choose r hr r' hr' hrr hσ using hS
  have h := Formalism.MainNotions.UnusedSlot80.KL.transport W (W.γA W.gam) (W.γE W.gam) (fun x => W.γE_ext _ x)
    (Formalism.MainNotions.UnusedSlot80.KL.γA_letE W _) r r' hrr hσ hfu
  refine ⟨(∏ t ∈ Finset.range e, r' t ^ (-(α t)).toNat) * (∏ t ∈ Finset.range e, r t ^ (α t).toNat) *
    (z * W.γA W.gam u), ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (Subalgebra.mul_mem _ hz (γA_mem W _ hu))
    · exact Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hr' t) _
    · exact Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hr t) _
  · refine h.trans ?_
    rw [show W.γA W.gam (W.π₀ * u) = W.γA W.gam W.π₀ * W.γA W.gam u from map_mul _ _ _, hγπ]
    congr 1; ring
end Formalism.MainNotions.UnusedSlot80.KWP
