-- Prove2me | solution 1 for GlobalTheory.GO.PSys.tup_lev_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:23.53075+00:00
-- url     : https://prove2.me/submissions/0abc0c82-bed9-486c-b392-77017454f893

import Mathlib
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
open GlobalTheory.GO.PSys
variable {X : Fields} {n : ℕ} {lam : X.Tau → DomWeight n} {S : GSD X.K} (Y : PSys X n p lam S)
variable {P : Places p O Kf} (T : PlTie X P) (hn : n = P.m + 1)
namespace GlobalTheory.GO.PSys
theorem _root_.solution {c : ℤ}
    (x : Y.ChiLift T c) (a : Y.Comp) (g : Y.Gam (Y.rep a)) (d : S.D) :
    T.tup hn (Y.N (g.1 • d)) = (Y.lev T hn x a).smul g (T.tup hn (Y.N d)) := by
  subst hn
  funext v
  rw [Y.N_smul]
  unfold Level.smul PlTie.tup gmap
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  refine Set.image_congr fun y _ => ?_
  funext i
  have h : (Y.u g.1).1 y = Matrix.mulVec ((ufGL X.E _ (Y.u g.1) : GL _ X.E) : Matrix _ _ X.E) y := by
    change _ = Matrix.mulVec (LinearMap.toMatrix' ((Y.u g.1).1 : Sp X.E (P.m + 1) →ₗ[X.E] Sp X.E (P.m + 1))) y
    rw [LinearMap.toMatrix'_mulVec]; rfl
  change T.iw v ((Y.u g.1).1 y i) = ∑ k, T.iw v (((ufGL X.E _ (Y.u g.1) : GL _ X.E) : Matrix _ _ X.E) i k) * T.iw v (y k)
  rw [h]
  simp [Matrix.mulVec, dotProduct]
end GlobalTheory.GO.PSys
