-- Prove2me | solution 1 for Formalism.L2.DIV.nabDelBaseChangeAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:19:07.340215+00:00
-- url     : https://prove2.me/submissions/ee4ae6dc-bdd9-4235-b7df-18e05c571719

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_6d.hex_8f.Thm_Formalism_L2_DIV_baseChangeTauLattice_holds
import Theorems.hex_b7.hex_07.Thm_Formalism_L2_DIV_bc_dualFr_lattice
import Theorems.hex_0a.hex_92.Thm_Formalism_L2_DIV_bc_at
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution (hbc : NabDelBaseChange) (hle : NabLeVV) (htl : TauLatLattice) (hdl : DualFrLattice)
    (hdf : BaseChangeDualFr) : NabDelBaseChangeAt := by
  intro E K K' _ _ _ _ _ _ j ι _ n emb lam L hL
  have hM : ∀ τ, Submodule.IsLattice K (tauLat emb τ L) := fun τ => htl E K ι n emb τ L hL
  have e1 : (fun τ => tauLat (fun τ => j.comp (emb τ)) τ L) = fun τ => bcLat j (tauLat emb τ L) :=
    funext fun τ => baseChangeTauLattice_holds E K K' j ι n emb τ L
  have e2 : (fun τ => dualFr (tauLat (fun τ => j.comp (emb τ)) τ L)) = fun τ => bcLat j (dualFr (tauLat emb τ L)) :=
    funext fun τ => by rw [baseChangeTauLattice_holds E K K' j ι n emb τ L, hdf K K' j n _ (hM τ)]
  unfold nabAt delAt nabAtr delAtr
  rw [e1, e2]
  obtain ⟨h1, h2⟩ := bc_at j hbc hle htl lam _ hM
  obtain ⟨h3, h4⟩ := bc_at j hbc hle htl lam _ fun τ => bc_dualFr_lattice hdl _ (hM τ)
  exact ⟨h1, h2, h3, h4⟩
end Formalism.L2.DIV
