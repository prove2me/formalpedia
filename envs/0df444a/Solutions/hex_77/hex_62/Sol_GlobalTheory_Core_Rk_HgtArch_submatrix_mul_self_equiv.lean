-- Prove2me | solution 1 for GlobalTheory.Core.Rk.HgtArch.submatrix_mul_self_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:34:16.5386+00:00
-- url     : https://prove2.me/submissions/258efdc3-687a-4e29-b280-1e4d57d43368

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open scoped ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.HgtArch
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
namespace GlobalTheory.Core.Rk.HgtArch
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] {A : Type} [CommRing A] (e : κ ≃ ι)
    (X Y : Matrix ι ι A) : (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
  (submatrix_mul_equiv X Y e e e).symm
end GlobalTheory.Core.Rk.HgtArch
