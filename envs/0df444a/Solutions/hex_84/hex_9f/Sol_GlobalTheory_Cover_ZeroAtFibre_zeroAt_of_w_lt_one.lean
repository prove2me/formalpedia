-- Prove2me | solution 1 for GlobalTheory.Cover.ZeroAtFibre.zeroAt_of_w_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:55.439432+00:00
-- url     : https://prove2.me/submissions/bca46532-ba4e-42d4-a695-b80e7f39049a

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_00.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializing
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroAtOfWLtOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e4.hex_44.Thm_GlobalTheory_Mean4O_Cover_ThroughFibre_exists_algPt_through
import Theorems.hex_dd.hex_27.Thm_GlobalTheory_NormExt_w_valAt_eq_one
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_TwistGen_exists_nhds
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.WholeFlag GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cover GlobalTheory.Cover.ZeroAtFibre
namespace GlobalTheory.Cover.ZeroAtFibre
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ (U : V.X.Opens) (f : V.X.functionField), (∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ (e : TrueGeo.Ext v) (y : AlgPt Y), below y.1 ∈ W → ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j → ⊤ ≤ yt ⁻¹ᵁ U → e.w (valAt (z ≫ V.j) f) < 1) → ∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → RegAt x f → ZeroAt x f := by
  intro F _ _ Y V p hp W hW U f hf x hxU hpx hreg
  rw [zeroAt_iff]
  refine ⟨hreg, fun hu => ?_⟩
  obtain ⟨N, hxN, hN⟩ := hu.exists_nhds
  obtain ⟨v, e, y, z, yt, hv, hyW, hz, hyt, hU, -⟩ :=
    GlobalTheory.Mean4O.Cover.ThroughFibre.exists_algPt_through F Y V p hp W hW (U ⊓ N) x ⟨hxU, hxN⟩ hpx
  have hc : yt (IsLocalRing.closedPoint e.O) ∈ U ⊓ N := hU (Set.mem_univ _)
  have h1 := GlobalTheory.NormExt.w_valAt_eq_one e yt (hN _ hc.2)
  rw [hyt] at h1
  have h2 := hf v hv e y hyW z yt hz hyt (fun q _ => (hU (Set.mem_univ q)).1)
  rw [h1] at h2
  exact lt_irrefl _ h2
end GlobalTheory.Cover.ZeroAtFibre
