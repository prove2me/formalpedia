-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.mov_iff_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:15.957755+00:00
-- url     : https://prove2.me/submissions/33bc31cf-371e-403c-947b-d658d336485b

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
import Theorems.hex_28.hex_a3.Thm_GlobalTheory_KFormsCmp_piChar_val
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
  (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
  (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ)
namespace GlobalTheory.KFormsCmp
theorem _root_.solution {i : ℕ} (γ : UF T.X.E (D.R.N i)) (a a' : APt T i) (z : T.X.K) :
    AmbientLatticeAvoidance.Mov T.Ch T.sel T.xi T.cst T.L abelian₂ dep γ a a' z ↔
      a'.2.1 = a.2.1 ∧ a'.2.2 = (fun v => γ.1 v) '' a.2.2 ∧
      ∃ (g : GLG T.X.E (D.R.N i) T.Pr.vGs) (c : GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K))),
        a'.1 = ((γ, g, c) : UF T.X.E (D.R.N i) × GLG T.X.E (D.R.N i) T.Pr.vGs ×
          GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K))) • a.1 ∧
        ∃ (zG : T.Pr.vGs → T.X.K) (zQ : QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K) → T.X.K),
          (∀ w, LocG T abelian₂ dep i a.2.1 w (g w) (zG w)) ∧ (∀ P, LocQ T abelian₂ dep i a.2.1 P (c P) (zQ P)) ∧
          z = (∏ w, zG w) * ∏ P, zQ P := by
  unfold AmbientLatticeAvoidance.Mov
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun g => exists_congr fun c =>
    and_congr_right fun _ => ?_
  generalize a.2.1 = b
  cases b with
  | none => exact ⟨fun h => h.2 rfl, fun h => ⟨fun _ hb => (Option.some_ne_none _ hb.symm).elim, fun _ => h⟩⟩
  | some al =>
    have e : ∀ (hh : g ∈ (T.L.levG i al).grp) (hc : c ∈ (T.L.levQ i al).grp),
        (((T.L.levG i al).chr ⟨g, hh⟩ * (T.L.levQ i al).chr ⟨c, hc⟩ : T.X.Kˣ) : T.X.K) =
        (∏ w, (((T.L.levG i al w).lam ⟨g w, hh w (Set.mem_univ _)⟩ : T.X.Kˣ) : T.X.K)) *
          ∏ P, (((T.L.levQ i al P).lam ⟨c P, hc P (Set.mem_univ _)⟩ : T.X.Kˣ) : T.X.K) := fun hh hc => by
      rw [Units.val_mul]
      exact congrArg₂ (· * ·) (piChar_val (fun w => (T.L.levG i al w).H) (fun w => (T.L.levG i al w).lam) g hh)
        (piChar_val (fun w => (T.L.levQ i al w).H) (fun w => (T.L.levQ i al w).lam) c hc)
    constructor
    · rintro ⟨h, -⟩
      obtain ⟨hh, hc, rfl⟩ := h al rfl
      exact ⟨_, _, fun w => ⟨_, rfl⟩, fun P => ⟨_, rfl⟩, e hh hc⟩
    · rintro ⟨zG, zQ, h1, h2, rfl⟩
      choose hh h1 using h1
      choose hc h2 using h2
      obtain rfl := funext h1
      obtain rfl := funext h2
      refine ⟨fun b hb => ?_, fun hb => (Option.some_ne_none _ hb).elim⟩
      obtain rfl := Option.some.inj hb
      have hh' : g ∈ (T.L.levG i al).grp := fun w _ => hh w
      have hc' : c ∈ (T.L.levQ i al).grp := fun P _ => hc P
      exact ⟨hh', hc', (e hh' hc').symm⟩
end GlobalTheory.KFormsCmp
