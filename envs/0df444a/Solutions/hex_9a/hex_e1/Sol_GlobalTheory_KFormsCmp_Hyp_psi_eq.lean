-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.psi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:35.001492+00:00
-- url     : https://prove2.me/submissions/d10aef6e-0963-4c28-ad72-cb7f77a1f4fc

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_22.hex_f3.Thm_GlobalTheory_KFormsCmp_mem_std
import Theorems.hex_b6.hex_34.Thm_GlobalTheory_KFormsCmp_qOf_ne
import Theorems.hex_e7.hex_17.Thm_GlobalTheory_KFormsCmp_cong_iff
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_KFormsCmp_disj
import Theorems.hex_45.hex_67.Thm_GlobalTheory_KFormsCmp_Hyp_disj
import Theorems.hex_87.hex_e8.Thm_GlobalTheory_KFormsCmp_sb_cases
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KFormsCmp_fr_spec
import Theorems.hex_8e.hex_6d.Thm_GlobalTheory_KFormsCmp_repY_mem
import Theorems.hex_b8.hex_2c.Thm_GlobalTheory_T_decoration_lift_std_lattice_reduction
import Theorems.hex_cd.hex_cb.Thm_GlobalTheory_T_integral_div_uniformizer_of_red_zero
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
import Theorems.hex_14.hex_19.Thm_GlobalTheory_TopInv_repY_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {T : ChainData D u μ}
  {abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R))}
  {dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) {a : APt T (D.R.m - 2 + 1)} {p : T.Lab (D.R.m - 2 + 1)} (h : Over T _ a p)
    {Y : Set (Sp T.X.E (D.R.N (D.R.m - 2 + 1)))} (hY : Y ∈ ybSet T.sel T.xi T.cst a.1.deco.1.N) (P : T.SB)
    (al : T.L.β (D.R.m - 2)) (x₀ : HomE T.X.E (D.R.N (D.R.m - 2)) (D.R.N (D.R.m - 2 + 1))) :
    PsiAt T.Ch T.sel T.xi T.cst (D.R.m - 2) P (T.L.h (D.R.m - 2) al P) x₀ ((frsF T.sel T.xi a.1 P).symm (repY Y)) =
      PsiAt T.Ch T.sel T.xi T.cst (D.R.m - 2) P (T.L.h (D.R.m - 2) al P) x₀ ((p.2.1.fr P).symm (repY Y)) := by
  classical
  rcases sb_cases P with ⟨w, rfl⟩ | ⟨Q, rfl⟩
  · have hf : frsF T.sel T.xi a.1 (inG T w) = a.1.deco.1.liftFr w := dif_pos w.2
    obtain ⟨s1, s2⟩ := GlobalTheory.T.decoration_lift_std_lattice_reduction _ _ _ _ a.1.deco w
    have hq0 : (qOf w.1 : T.X.E) ≠ 0 := Nat.cast_ne_zero.2 (qOf_ne w.1)
    let k : T.AutX (D.R.m - 2 + 1) := (a.1.deco.1.liftFr w)⁻¹ * p.2.1.fr (inG T w)
    have hk0 : ∀ x, a.1.deco.1.liftFr w (k x) = p.2.1.fr (inG T w) x := fun x => LinearEquiv.apply_symm_apply _ _
    have hk1 : k ∈ GLint T.X.E _ w.1 := fun x => by
      rw [← s1, hk0, ← fr_spec p.2.1 (inG T w) x, h.lat]
    have hk := (cong_iff (GlobalTheory.T.integral_div_uniformizer_of_red_zero _ _ H.hX H.hP _ w.2) k).2 ⟨hk1, fun x hx => by
      rw [← s2 _ ((hk1 x).2 hx), hk0, h.frG w x hx]⟩
    have hx : (qOf w.1 : T.X.E) • (p.2.1.fr (inG T w)).symm (repY Y) ∈ stdAt T.X.E _ w.1 := by
      rw [← fr_spec p.2.1 (inG T w), map_smul, LinearEquiv.apply_symm_apply, h.lat]
      exact repY_mem hY (P := inG T w) w.2
    have h3 := hk.2 _ hx
    rw [map_smul, ← smul_sub, inv_smul_smul₀ hq0] at h3
    have h4 : k ((p.2.1.fr (inG T w)).symm (repY Y)) = (a.1.deco.1.liftFr w).symm (repY Y) := by
      rw [LinearEquiv.eq_symm_apply, hk0, LinearEquiv.apply_symm_apply]
    rw [h4] at h3
    have h5 := H.hL.psiInv al (inG T w) x₀ ((p.2.1.fr (inG T w)).symm (repY Y)) _ fun l => by
      rw [if_pos w.2, pow_zero, inv_one, one_mul]
      exact (mem_std _).1 h3 l
    rw [add_sub_cancel] at h5
    rw [hf, h5]
  · have hf : frsF T.sel T.xi a.1 (inQ T Q) = a.1.fr Q := dif_neg (H.disj Q)
    rw [hf, h.frQ]
end Hyp
end GlobalTheory.KFormsCmp
