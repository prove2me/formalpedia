-- Prove2me | solution 1 for RandomDimReduction.Channel.clean_implementationJointCircuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:27.79178+00:00
-- url     : https://prove2.me/submissions/caed0c81-bc6f-48f1-85c7-db4e0cc2abb8

import Definitions.hex_16.hex_b8.Def_RDR_Implementation_Data
import Lean
import Definitions.hex_02.hex_d8.Def_GTAlternating_Bases_Model
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations
import Definitions.hex_8a.hex_1e.Def_RDR_HookContent_Forward
import Definitions.hex_02.hex_e2.Def_RandomDimReduction_Channel_Algorithm
import Definitions.hex_25.hex_26.Def_RandomDimReduction_Channel_Circuits
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_5e.hex_b9.Def_RandomDimReduction_Channel_Moment
import Definitions.hex_3a.hex_04.Def_RandomDimReduction_Channel_Representations
import Definitions.hex_52.hex_05.Def_RandomDimReduction_Channel_Schur
import Definitions.hex_32.hex_60.Def_RandomDimReduction_Channel_Tensor
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBot
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_46.hex_77.Thm_OAI_Saxl_irreducible_equiv_specht
import Theorems.hex_29.hex_c3.Thm_OAI_Saxl_pieri_strip_restriction
import Theorems.hex_23.hex_9b.Thm_OAI_Saxl_polytabloid_rowWord
import Theorems.hex_5b.hex_bd.Thm_OAI_Saxl_specht_irreducible
import Theorems.hex_65.hex_af.Thm_OAI_Saxl_specht_rows_of_hom
import Theorems.hex_2b.hex_95.Thm_QAlgorithms_Papers_Independent_Extend50_P31_irreducible_twirl
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_49.hex_81.Thm_QAlgorithms_Papers_Independent_Next46_P26_hookLengthFormula
import Theorems.hex_32.hex_3f.Thm_QAlgorithms_Papers_Independent_Renew46_P26_lemma_5_4
import Theorems.hex_24.hex_be.Thm_QAlgorithms_Papers_Independent_Renew46_P26_local_yjm_relations
import Theorems.hex_59.hex_7c.Thm_RandomDimReduction_Channel_HookContent_hookContent_uniform
import Theorems.hex_86.hex_c7.Thm_RandomDimReduction_Channel_exists_unitaryCircuit
import Theorems.hex_bd.hex_33.Thm_RandomDimReduction_Channel_lemma_B_1
import Theorems.hex_80.hex_37.Thm_RandomDimReduction_Channel_lemma_B_2
import Theorems.hex_ac.hex_11.Thm_RandomDimReduction_Channel_spechtModel_properties
import Theorems.hex_32.hex_47.Thm_RandomDimReduction_Channel_theorem_5_3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open RandomDimReduction.Channel renaming inclusionMatrix → aa,registerFiberEmbedding → ag,basisPermutationUnitary → ah,implementationDataWidth → ai,basisColumn → ak,flattenHookGrid → al,fourierArenaWidth → ao,inductionPhysicalWidth → aq,evaluateReversibleProgram → ar,horizontalStripDownProbability → av,implementationSeededWidth → aw,stripTableauCoefficient → ax,successorCandidateWidth → ay,AlphabetStripMultiplicity → aB,stripRowWidth → aC,wordCosetWidth → aD,ImplementationChoice → aE,implementationSeedWidth → aF,stripChainPositionColor → aG,tableauOutputInitWidth → aH,finiteWireEncoding → aI,attachBits → aJ,youngTableauCoordinates → aK,embeddingCircuit → aL,weightIndexEncoding → aM,permutationPrefixArray → aN,flagControlledUnitary → aO,liftWireMatrix → aP,prefixYoungTableau → aQ,splitSelected_attachBits → aR,Unselected → aS,HorizontalStripChain → aT,splitSelected → aU,fourierInductionSelection → aV,groupBinaryEncoding → aW,youngFiniteUnitary → aX,fourierStageWord → aY,zeroPadEmbedding → aZ,stabilizerArenaWidth → a0,probabilityRotationAngle → a1,successorAssemblyWidth → a2,registerControlledUnitary → a3,ImplementationChoiceSpace → a4,stripChainWeights → a5,inclusionMatrix_isometry → a6,fourierArrayMovePermutation → a7,gridSuccessorShape → a8,uniformAmplitude → a9,fourierStageIndexWord → a_,appendStandardTableau → ba,tableauBitWord → bb,fourierArenaEquiv → bc,shapeStripSynthesis → bd,implementationDataUnitary → bf,youngFiniteTableau → bg,unitaryExtensionMatrix → bh,horizontalStrip_row_corner → bj,schurOutputSpechtBits → bk,stripTableauStepProbability → bl,shapeStripFourierColumns → bm,realRotationUnitary → bn,schurOutputWidth → bo,stripPathArenaWidth → bq,finiteUniformChannel → br,physicalWordBitsEquiv → bs,stabilizerArenaPack → bt,fourierStageWord_at → bu,wordCosetBits → bw,horizontalStripDownWeight → bx,alphabetStripTableauEquiv → bz,stripStepWidth → bA,stripChainVector → bB,horizontalStripIntegerNode → bC,physicalWordEmbedding → bD,fourierNormalization → bE,implementationWordWidth → bF,implementationJointWidth → bH,implementationDataInput → bI,SortedBoundedWordBits → bJ,fourierShapeCopyPermutation → bK,computedXorWireMap → bO,fourierMultiplicityEmbedding → bP,implementationDataChannel → bQ,shiftedRowLength → bR,youngFiniteAppendEmbedding → bT,sharedInputSelection → bU,stripPieriMatrix → bV,stripChainBase → bW,reversibleOpEquiv → bX,lastCosetEquiv → bY,sortedBoundedOrbitMap → bZ,youngFourierMatrix → b0,youngInductionMatrix → b1,wordCosetTableauSelection → b2,registerFiber_suffix → b3,registerFiber_prefix → b4,implementationChoiceBound → b5,wordSortedEncoding → b6,shapeStripSchurMatrix → b7,composeCircuit → b8,inductionGlobalInputFrame → b9,boundedCosetFourierEmbedding → b_,stripStepPack → cd,rejectionWidth → ch,sharedOutputSelection → cj,dataLabelBitEmbedding → ck,appendBitsEquiv → cn,negativeShiftedRows → cp,implementationValueWords → cq,fiberIsometry → cr,successorPreparationRegisterWidth → ct,colorWord → cu,twoLevelUnitary → cv,successorUpWidth → cw,fourierArrayEmbedding → cx,labelledColumnMatrix → cy,InductionSourceIndex → cz,stripStepIndexEquiv → cA,naturalHookProduct → cB,implementationSeededUnitary → cC,eraseYoungCorner → cD,fourierCandidateEmbedding → cE,schurOutputIndexBits → cF,booleanComputeProgram → cG,lastTransversal → cK,ColorStabilizer → cL,shapeStripSchurCoordinates → cM,dyadicArctanHorner → cN,YoungPredecessor → cO,shapeStripPhysicalColumn → cP,evaluateReversibleProgram_append → cQ,wireCoordinates → cR,selectedCircuit → cS,fourierQuantumPrefixUnitary → cT,SchurOutputWire → cU,AddableGridCell → cV,youngAppendEmbedding → cW,wordCosetSchurUnitary → cY,stabilizedLinearMap → cZ,schurOutputCosetSelection → c0,youngSpechtBitEncoding → c1,shapeStripBlockFourier → c2,booleanOracleState → c3,rotationHalfFloor → c4,multiplexRotation → c5,liftWireUnitary → c6,injectionState → c7,finiteTensorPermutationRep → c8,physicalWordBits → c_,pairEmbedding → db,castYoungTableau → dc,stripPathArenaPrefix → dd,sigmaFiberEmbedding → df,finiteChannelMixture → dh,youngOrthogonalMatrix → dj,naturalWeightState → dk,rotationParameterInput → dm,youngFiniteBranchMatrix → dn,stripSharedWidth → dq,commonDenominatorWeight → dr,FourierIndex → ds,stripChainPositionColor_lt → dt,youngPredecessorRowEmbedding → dv,stripChainBoundedTableau → dw,shapeStripLabel → dx,boundedCosetRawEmbedding → dy,tableauEncodingIn → dz,commonWeightWidth → dA,TableauFourierHistory → dB,implementationChoiceWords → dD,labelledFourierMultiplicity → dE,inductionGlobalBealsUnitary → dF,youngEdgeCorner → dG,successorIntegerWeights → dH,wordCosetOracleCost → dI,rotationAngleWidth → dJ,candidateDecodeWord → dK,stripWeightWordWidth → dM,padInput → dN,interlacingIntegerDenominator → dO,BlockXorWire → dR,fourTransferSelection → dS,PreparedWireEmbedding → dT,stripColumnRegisterWidth → dU,schurOutputSpechtIndexBits → dV,dataStageBits → dW,colorPrefixRegisterWidth → dX,splitOutput → dZ,partialWeightPreparationFactors → d0,implementationSeedPrimitiveCost → d1,wordCosetStabilizerSelection → d2,schurOutputBits → d3,sigmaPartialTrace → d4,selectedCircuitWire → d6,registerSuffixPermutation → d7,dataInitialLabelEmbedding → d8,youngRestrictedBlock → d9,controlledWireMatrix → d_,YoungInductionOutput → ed,PrefixColorFiber → ee,inductionGlobalOutputColumn → ef,tableauOutputProcessorCircuitCost → eg,naturalCellBits → eh,inductionConjugatorAt → ek,reindex_mul → el,fourierClassicalPrefixUnitary → en,basisPermutationUnitary_apply → eo,rotationParameterProgram → es,gridSuccessor → eu,dataPrimitiveCircuitCost → ew,stripPhysicalColor → ey,stripChainTableau → ez,multiplicityLeftMatrix → eD,isometryPairMatrix → eE,dataFlagProcessorSelection → eF,TableauExtends → eG,ReversibleOp → eH,ImplementationDataWire → eI,relabelSemistandard → eJ,rejectionFailure → eK,inductionTagWord → eL,finiteFourierMatrix → eM,packFour → eN,finiteComputedXorMap → eO,candidateTransferBooleanCost → eP,blockTargetSelection → eQ,alphabetStripWeylCoordinates → eR,stabilizerPrepSelection → eT,dataHighWordPermutation → eV,naturalEliminationFactors → eW,blockXorPack → eX,productFiberEmbedding → eY,hornerLoopProgram → e4,colorPrefixWeight → e5,shapeStripMatrix → e6,evaluateReversibleProgram_cons → e7,dataRawSelection → e8,unitaryBasisChannel → e9,stripArenaPreparedVector → e_,schurOutputColumnInput → fa,rotationAngleBooleanCost → fb,orthogonalIsometrySwap → fe,fourierMoveCandidateWire → ff,fixedRightBasisEmbedding → fh,implementationSampledMultiplicity → fi,youngTableau_coordinate_bound → fj,wordBitsAction → fk,tableauOutputProcessorUnitary → fl,schurOutputPreparationUnitary → fm,inductionControlWord → fo,stabilizerPrefixUnitary → fp,positiveDenominatorWord → fq,packInductionBits → ft,implementationSeededRawSelection → fu,flagWireSelection → fv,dataFullEmbedding → fw,youngMatrixAt → fx,wordCosetPack → fy,stripStepColumnTarget → fA,semistandardThreshold → fB,gridHookWidth → fC,fourierCosetSelection → fD,tableauOutputPreparationData → fE,successorAssemblyCircuitCost → fF,prefixArrayPack → fG,implementationSeededInput → fH,fourierPreparePermutation → fI,appendedRegisterEmbedding → fJ,youngEdge_card → fK,reversibleOpBounded → fL,inductionInputFrame → fM,wordSortPermutationEncoding → fN,tableauWireSelectionIn → fO,stripGridIntegerWeight → fP,stripAlphabetEmbedding → fQ,implementationSeededColumns → fR,permutationArrayWord → fS,liftWireEquiv → fT,inductionGlobalSeedFrame → fU,implementationSeededSpechtSelection → fW,fourierArenaCosetUnitary → fX,completedProbabilityWord → fY,seedBitEmbedding → fZ,fourMidSelection → f0,clearPrefixArray → f1,sumFrameSelection → f3,sandwichLinearMap → f4,prefixPermutation → f5,lehmerPrefixArray → f6,finiteUniformMass → f7,tableauPartner → f8,schurOutputColumnEmbedding → f9,implementationInputChannel → f_,wordCosetTableauStage → ga,wordCosetFourierSplit → gb,stripPathArenaUnitary → gd,fourierIndexStageWord → gf,dataFullBits → gg,stripStepClassicalPermutation → gh,stabilizerPrefixFactors → gj,parameterTwoLevelRotationCost → gk,inductionYoungSizeBound → gl,implementationPhysicalChannel → gm,cosetCoordinateWord → gn,balancedWordUnitary → gp,schurOutputPreparationCircuitCost → gr,tableauFourierHistoryPack → gu,implementationSchurFinish → gv,dimension_extra_bit_bound → gw,stripStepClassicalFactorCost → gx,singleBit → gy,rejectionSample → gz,inductionConjugatorSizeBound → gA,fourierArrayWord → gB,BoundedWordBits → gC,sumFramePack → gD,stripStepCandidateWire → gE,stripAlphabetWord → gF,naturalEliminationStep → gG,fourierStageWord_array → gH,weightEliminationUnitary → gI,tableauCosine → gJ,stripPathArenaPack → gK,implementationJointInput → gL,fourierTableauWire → gM,splitSelected_liftWireEquiv → gN,fourierShapeCopyIndexSource → gO,youngRepresentationAt → gP,inductionTagSelection → gQ,inductionOutputColumn → gR,fourierInductionIndex → gS,tableauBitWord_cell → gT,otherIndices → gU,booleanOutputTarget → gV,rejectionTrials → gW,gateListCircuit → gX,ShapeStripIndex → gY,wordBitSelection → gZ,tableauLocalPair → g0,successorPreparationControlled → g1,stripEndpointRowLengthWord → g2,schurOutputSpechtSelection → g3,schurOutputFormatSelection → g4,inductionGlobalIsometry → g5,implementationJointChannel → g6,fourierArrayWire → g7,FourierWorkIndex → g_,stripZeroCell → hO,wordCosetTableauWire → hZ,selectedWireSumEquiv → h5,prefixArraySelection → h6,implementationChoiceWordsCost → h7,implementationChoiceBound_pos → h8,fourierMoveArrayWire → h9,colorPrefixIndicator → h_,blockTargetEmbedding → ia,wordCosetSchurCircuitCost → ib,fourierQuantumStepUnitary → ic,youngLocalQubitUnitary → ie,suffixWire → ig,stripCleanupPacked → ij,sigmaPairEmbedding → ik,inductionSeedFrame → il,denominatorProduct → ip,dataStageIndexBits → iq,booleanListProgram → ir,sharedPrivateEnvironmentBits → iu,fourierArenaInductionUnitary → iv,candidateTransferPermutation → iw,sigmaMatrixBlock → ix,prefixYoungTableau_cells → iy,inductionFactorSizeBound → iz,youngEdgeCorner_mem → iA,wordSortPermutation → iB,tensorWordDimension → iC,selectCircuitOutput → iD,youngBranchProjection → iE,stripGridWeightFactor → iF,inductionSwapFunction → iG,candidateQuotientWord → iH,TableauOutputInitWire → iI,xorWireEquiv → iJ,wordCosetCleanupPermutation → iL,rationalSqrtFloor → iN,permutationArrayInverseCost → iO,interlacingIntegerNumerator → iP,inductionRestGood → iQ,implementationJointPrimitiveCost → iR,implementationInputWordEmbedding → iS,dataHighWordInput → iT,youngCoordinateGateCost → iU,stabilizerPrimitiveCost → iV,permutationArrayProduct → iW,fourierStageEnvironment → iX,dataControlledProcessor → iY,blockXorBooleanFunction → iZ,implementationSeededCircuitCost → i0,upYoungWordUnitary → i1,successorUpUnitary → i2,successorHookWords → i3,stripCleanupRawEquiv → i4,stripArenaCleanupSelection → i5,selectedCircuitEnvironment → i6,schurOutputGTFormatUnitary → i7,rationalFamilyWeight → i8,permutationArrayLeftDivide → i9,parameterInstruction → i_,parallelXorWireMap → ja,liftWireMatrix_apply → jb,inductionLabelWord → jc,implementationChoicesEquiv → jd,dataDecodedTableau → je,coordinateWordDecode → jf,YoungSuccessor → jg,StripGridInput → jh,StripChainAtLength → ji,mapReversibleOp → jj,blockTargetBits → jk,wordCosetPrimitiveCost → jl,stripStepLamWire → jm,sortedBoundedGroupLeft → jn,schurOutputGTSelection → jq,schurOutputGTFormatCircuitCost → jr,labelledFourierRegroup → jt,inductionOldWord → ju,inductionGlobalJointInputFrame → jv,castYoungTableau_apply → jx,boolean_good_cons_head → jy,wordCosetRecoverCanonical → jz,stripWeightFactorWordCost → jA,stripStepEndpointFunction → jB,naturalPreparationUnitary → jC,stripTableauHistory → jE,rejectionProductMap → jF,injectionSecondWire → jG,inductionIndexValue → jH,dyadicRotationAngle → jI,unflattenHookGrid → jJ,prefixArrayReindexedSelection → jK,inductionLastWord → jL,inductionGlobalCleanSizeBound → jM,implementationDataCircuitCost → jN,hornerInitProgram → jO,fourPrepSelection → jP,boundedWordAction → jQ,stripStepCellEncoding → jR,stabilizerPrefixState → jS,fiberCard → jT,candidateMultipleWord → jU,tableauPairIn → jW,shapeStripPhysicalSector → jX,dyadicAccuracy → jZ,StripActiveRow → j0,tableauOutputInitPermutation → j1,stripStepNuWire → j2,permutationLehmerCoordinates → j3,horizontalStripIntegerWeight → j4,fourierArenaAlgorithmUnitary → j5,cellPairPartner → j6,wireDiscardCircuit → j7,seedFirstBitsEquiv → j8,coherentSeedMatrix → j9,booleanGateProgram → j_,wordSortPermutationCost → ka,wordCosetStabilizerWire → kb,wordCosetFourierUnitary → kc,wordCosetCleanupFactors → kd,unitaryExtension → ke,tableauCellSelection → kg,swapYoungTableau → kh,stripEndpointColumnCost → ki,stripCleanupSumFrame → kj,rotationAngleProgram → kk,rejectionProductGood → kl,rejectionExpectation → km,probabilityAngleBits → kn,padBooleanValues → ko,packInductionTag → kp,intertwinerMultiplicity → kr,inductionOutputFrame → kt,fourierLeftRowMatrix → ku,dataHighWordFunction → kv,dataClassicalOracleCost → kx,cellPairEncoding → ky,multiplicityCoordinateEquiv → kA,matchedFourierCapacity_fits → kB,inductionTableauOutputEquiv → kC,inductionPhysicalIndexEquiv → kD,inductionInputFrame_eq_pack → kE,implementationSeededFactors → kF,implementationChoiceChannel → kG,successorPartialWeightBooleanCost → kH,stripCellWord → kI,upOldTableauWidth → kK,secondCircuitWire → kL,outputEnvironmentSplit → kM,inductionLastWire → kN,inductionGlobalSwapUnitary → kO,encodedNaturalPreparationUnitary → kP,dataTableauPermutation → kQ,basisPermutation_mul_basis → kT,arctanHorner → kU,DenominatorInputs → kV,wirePermutationBits → kW,stripStepGridTarget → kX,stabilizerCosetStep → kY,shapeStripRowAction → kZ,programCleanCircuit → k0,tableauSine → k3,fourierFlagWire → k4,copyWireProgram → k5,stripPathArenaCircuitCost → k6,semistandardThreshold_mem → k7,schurOutputCosetEmbedding → k8,packInductionBits_control → k9,implementationDataFactors → k_,wordPermutationAction → la,wordCosetRawEmbedding → lb,tableauFourierHistory → ld,stripWeightFactorWord → lf,stripGridNodeWordCost → lg,stripColumnControlled → lh,stabilizerPrepareStep → lj,fourierArenaCleanCost → lk,dyadicHypotenuseFloor → ll,dataFlagProcessorWire → ln,conditionalInvolution → lq,candidateQuotientCost → lr,bits_eq_of_colorWords → lu,wordCosetUnitary → lv,tableauFormatWidth → lx,stripRemovedEdge → ly,prefixBitEmbedding → lz,implementationJointCircuitCost → lA,implementationFinalCircuitCost → lB,fourierControlWire → lC,firstCircuitWire → lD,cleanCopyProgram → lE,angleFinishProgram → lF,tableauContentDifference → lI,stripPathStepCircuitCost → lJ,reversibleProgramCircuit → lK,prefixPadBits → lL,inductionTransversalWord → lM,inductionSwapBooleanCost → lN,booleanControlledCircuit → lO,xorTargetPermutation → lP,wordCosetCanonicalPermutation → lQ,truncateYoungTableau → lR,tableauCanSwap → lS,successorCandidateWidth_bound → lT,stripStepClassicalCircuitCost → lU,schurOutputCosetPack → lV,rotationTangentFloor → lW,restrictCircuitInput → lX,packInductionBits_at → lY,orthogonalSwapFamily → lZ,inductionControlWire → l0,hookRowMask → l1,hookColMask → l2,denominatorProductBooleanCost → l3,dataValidPermutation → l4,dataShapePermutation → l5,cellPairCosine → l6,basisPermutation_mul → l7,WordCosetFiber → l8,wordCosetFourierPack_at → l9,stripEndpointColumnWord → ma,lastCosetAssemble → mc,hornerStepProgram → md,effectiveSecondInput_lt → me,controlledUnitary → mf,commonWeightWords → mg,tableauOutputInitCircuitCost → mh,stripUpperNodes → mi,shapeStripMultiplicityAction → ml,partialWeightPreparationStep → mm,oneHotWord → mn,fourierArenaAlgorithmFactors → mo,colorWordPrefix → mr,stripFrameWireEquiv → mv,sharedRegisterWidth → mw,dataSpechtSelection → mx,candidateEncodeWord → my,booleanControlInput → mz,tableauGridBooleanCost → mC,stripIntegerWeightWord → mD,stabilizerPrefixCircuitCost → mE,shapeStripFixedMultiplicity → mF,permutationArrayProductCost → mG,notWireEquiv → mH,liftWireEquiv_selected → mI,inductionTagIndexEquiv → mJ,inductionGlobalFactors → mK,denominatorProductWord → mL,candidateRemainderWord → mM,TableauDifferenceInput → mP,successorMask → mQ,rationalFloor → mR,cosetLastWord → mS,wordCosetFactors → mT,stripStepRowWire → mU,stripStepColWire → mV,fourierLabelWire → mX,wordCosetDividePermutation → m0,stripPartialWeightWordCost → m2,stripChainCuts → m3,schurShapeGrid → m4,schurHighLabelFlag → m5,pairRadius → m6,inductionSeedFrame_eq_pack → m8,inductionLabelWire → m9,implementationJointUnitary → m_,fourierShapeCopyAt → nb,extendAdjacent → nc,cellCoordinateBits → nd,RejectionSeedWidth → ng,wordCosetRawSelection → nh,tableauFourierRecover → ni,tableauCoordinateWord → nj,outputTableauPosition → nm,gateListCircuit_input → nn,fourierArenaCosetCost → np,constantLeftEmbedding → nq,colorPrefixControlled → nr,stripIntegerWeightFactors → nt,fourierPreparedInputFrame → nv,fixedEnvironmentEmbedding → nw,dataOutputColumnEmbedding → nx,wordCosetCircuitCost → ny,upGridWidth → nA,stripPathStepUnitary → nB,shapeTableauEncoding → nC,rotationParameterRun → nD,inverseFourierRow → nE,inductionInputLambda → nF,implementationTrials → nG,fourierCandidateWire → nH,encodedWordEmbedding → nI,effectiveSecondInput → nJ,cosetWordPermutation → nK,compileReversibleProgram_unitary → nL,balancedQubitUnitary → nM,SpechtModel_trace → nN,youngFiniteTableau_shape → nO,wordCosetSwapPermutation → nP,tableauFormatPermutation → nQ,tableauFormatCircuitCost → nR,successorAssemblyUnitary → nS,stripStepGridPermutation → nT,schurOutputFormatUnitary → nU,predecessorTableauxEquiv → nV,liftWireEquiv_unselected → nW,inductionTagSumEmbedding → nX,gridInsert → nY,dataSpechtStageEmbedding → nZ,IsYoungCorner → n0,FourierMultiplicityIndex → n1,successorPreparationCircuitCost → n2,fourierArenaAlgorithmFactorCost → n3,compileReversibleProgram_length → n4,uniformSeedIsometry → n5,stripWordPathMatrix → n6,stripRemovedDiagram → n7,schurValidLabelFlag → n8,rejectionBitSamples → n9,reindexStarAlgEquiv → n_,inductionConjugator → oa,arrayWordLookupCost → ob,alphabetStripMatrix → oc,youngWordUnitary → od,youngRepresentationAt_adjacent → oe,youngFourierBranchEquiv → og,wordCosetRawPermutation → oh,stableLetterRank → oj,positiveDenominatorCost → om,inputDenominator → oo,inductionTagSwap → oq,inductionOutputIsometry → os,basisPermutation_conjTranspose → ou,adjointCircuit → ov,flattenedSuccessorPartialWord → oy,zeroExcept → oz,youngCoordinateUnitary → oA,wordSortedBitsCost → oB,wordSortPermutationBit → oC,tableauCellCoordinates → oD,stripUpperNodeWord → oE,stripChainTableau_snoc → oF,stripArenaWireSumEquiv → oG,partitionInclusion → oH,fourierQuantumStepCost → oI,diagram_colLen_le_card → oK,dataProcessorSelection → oL,cosetWordMap → oM,cosetRowWord → oN,completedNumeratorCost → oO,colorPrefixPartialWord → oP,colorPrefixPartialCost → oQ,cellPairSine → oR,booleanControlledGates → oS,booleanControlComputed → oT,SharedRegisterWire → oU,successorTransferPermutation → oW,successorAssemblyPermutation → oX,stripStepRowClearPermutation → oY,restrictCircuit → oZ,registerControlledUnitaryHom → o0,finiteComputedXorPermutation → o1,booleanDataWire → o2,andXorWireEquiv → o3,snocBitsEquiv → o5,schurSwap → o6,bitWidthEquiv → o8,WordCosetWire → o9,youngCorner_eq_rowEnd → o_,upEncodedTableauFrame → pa,stripPathArenaFactors → pb,schurOutputFormatWire → pd,inductionSourceLambda → pe,implementationSamples → pg,adjacentPairEmbedding → ph,wordCosetProductPermutation → pk,successorUpCircuitSizeBound → pl,successorDiagramPermutation → pn,stripWeightPathFiniteMatrix → po,stripStepRowCopyPermutation → pq,stripGridRowCount → pr,stripCleanupWidth → pv,rotationInputBits → pw,rejectionBitWords → px,reindexUnitaryHom → py,inductionTagWidth → pz,gateListAsUnitary → pA,dataProcessorWire → pB,youngBranchEmbedding → pC,upTableauFrame → pE,swapPairBit → pG,successorPreparationAtGrid → pH,stripStepColumnPermutation → pI,stripStepColumnInput → pJ,stripIntegerWeightWordCost → pK,stripFrameIndexEquiv → pL,shapeStripWord → pM,rotationHalfPreFloor → pN,physicalWordBits_row → pO,permutationArrayInverseBit → pP,mul_basisPermutation → pQ,involutionReflectionMatrix → pR,gridHook → pS,fourierPreparedOutputFrame → pT,foldl_gateMatrix_mul → pU,finiteEncodingSwitch → pV,dataSpechtWire → pW,dataSeedDecoderPermutation → pX,cosetWordBooleanCost → pY,colorPrefixPreparationCost → p0,boundedCosetGroupEmbedding → p3,appendStandardTableau_last → p4,youngSpechtModel → p5,injectionProgram → p7,circuitLinearMap → p8,circuitKraus → p9,unflatten_flattenHookGrid → p_,tableauPartner_of_canSwap → qa,stripEndpointRowArrayCost → qb,relabelSemistandard_cells → qc,flattenedStripPartialWord → qd,blockXorFinitePermutation → qe,unitaryExtensionHom → qf,tableauPartnerEquiv → qh,inductionGlobalInput_seed_orthogonal → qi,implementationPhysicalInputSelection → qj,gridHookProductWord → qk,fourierRowEmbedding → ql,fourierArrayWord_at → qm,fourierArenaAtWidth → qn,encodedWord_finProd → qo,complexPlaneUnitary → qr,candidateEncodeCost → qt,candidateDecodeCost → qu,xorTargetWord → qv,wordCosetSortPermutation → qw,tableauWordIn → qy,spechtDim_pos → qA,sharedUnitaryComposition → qB,shapeStripPhysicalBranch → qC,rejectionWord → qD,inductionSwapPermutation → qE,inductionRestBooleanCost → qF,givensUnitary → qG,cosetWorkWire → qH,dyadicBitWeight → qM,arrayWordLookup → qN,youngCorner_rowLen → qO,wordBitsAction_mul → qQ,stripStepCellInput → qR,stripPathArenaStep → qS,spechtDim_eq_card_standardTableaux → qT,rejectionWidth_pos → qU,injectionFirstWire → qW,complexPlaneMatrix → qX,cellPairDifference → qY,StripEndpointInput → qZ,reindex_one → q1,permutationArrayInverse → q2,fourWireB → q3,commonWeightPartialWord → q4,blockXorMap → q5,blockRecoverPermutation → q6,youngCharacter_eq_spechtCharacter → q7,involutionReflectionMatrix_mulVec → q8,intertwinerMultiplicity_character → q9,uniformBitsColumn → rb,tableauContentDifference_ne_zero → rg,suffixEnvironmentEquiv → rh,stripPartialWeightWord → rj,stripFrameReorder → rl,stripColumnPreparation → rm,stripColumnCircuitCost → rn,rotationAngleBits → ro,reindexWireSource → rp,krausLinearMap → rt,inductionSwapFunction_involutive → ru,inductionInputTag → rv,dataRawOutputWire → ry,countBits_eq_card → rz,castCellPair → rC,boolean_good_cons_tail → rD,booleanControl_wire_ne → rE,blockXorTarget → rF,TableauFormatWire → rG,standardTableau_has_predecessor → rH,isotypic_product_identity_entry → rI,appendStandardTableau_prefix_at → rJ,youngEdgeCorner_erase → rK,weightIndex_bit_bound → rL,tensorPermutation_rep → rM,prefixUnselectedEquiv → rO,disjointPairEmbedding → rP,stripGridRowWord → rQ,packFour_D → rS,packFour_C → rT,packFour_A → rU,inductionSeedTag → rV,inductionOldWire → rW,fullTableauSplit → rX,fourierWorkWidth → rY,encodedSigmaPair → rZ,cosetActionInput → r2,ListsGrid → r3,stripGridNode → r4,sortedLetters → r5,gateAsUnitary → r7,wordStableRankOneHot → r9,wideDenominatorWords → r_,tableauPrefixGridBit → se,tableauPartner_of_not_canSwap → si,schurOutputGTUnitary → sj,schurOutputCosetPack_selected → sm,registerControlledUnitary_one → sn,registerControlledUnitary_mul → ss,gridAddable → su,dataShapeProgramCost → sv,coordinateWordEncode → sw,cellPairMix → sy,appendStandardTableau_partner → sA,CellPair → sB,tableau_adjacent_row_content → sC,successorUpSeed → sE,stripStepExpand → sF,stableLetterKey → sG,schurOutputCosetSelection_at → sH,inputWeightMask → sI,inductionGlobalPairEmbedding → sJ,gridHookFactors → sK,appendStandardTableau_prefix → sL,appendStandardTableau_cosine → sM,unflattenStripGrids → sN,tableauFormatOutput → sO,swapStandardTableau → sP,productSeedBitIndex → sQ,gridHookProductCost → sR,dataTableauFunction → sS,booleanOutputSource → sT,StripCleanupRawWire → sU,youngBranchEmbedding_single → sV,xorFirstWord → sW,gridHookWord → sY,fourWireA → sZ,GridLower → s0,wordStableRankCost → s3,tableauFormatInput → s5,successorPartialWeightWord → s6,stripLowerNodeWord → s7,stripEndpointRowLengthCost → s8,stabilizerPrepSumEmbedding → s9,stabilizerFourierSelection → s_,inductionGlobalOutputFrame → tb,fourIndexEquiv → tc,dataOutputWire → td,cosetGroupWire → te,candidateTransferSizeBound → tf,appendStandardTableau_sine → tg,wordSortedEncoding_action → th,tableauPartner_involutive → ti,parameterZeroRotationCost → tj,outputEnvironmentAssemble → tk,fourierArenaInductionCost → tl,flattenedSuccessorWeights → tn,wordCosetSwapBits → tp,traceSeedRegister → tq,tableauShape_card → ts,stripGridNodeWord → tv,sortedBoundedWord → tw,dataValidFunction → tA,dataShapeFunction → tB,dataHighEmbedding → tC,cosetProductInput → tD,FourierArenaIndex → tF,youngEdgeCorner_isCorner → tG,wordBitsAction_fixed_iff → tI,stripRowTableauEmbedding → tK,shapeCastStandardTableau → tM,inductionTagSwap_control → tN,inductionGlobalBealsStep → tO,fourTransferSumEmbedding → tP,boundedWordBitsInclusion → tQ,blockXorInput → tR,blockTargetBits_selected → tS,stripStepRowClearSource → tT,sharedRegisterBitsEquiv → tU,rotationSinFloor → tV,rotationCosFloor → tW,reindexWireSource_clean → tX,prefixArraySumEmbedding → tY,gridHookWordCost → t3,gridAddable_diagram_iff → t4,fourWireD → t5,fourWireC → t6,dataTableauInput → t7,dataSeedDecoderFunction → t8,cosetWordMap_involutive → t9,cosetDivideInput → t_,computedBitAngle → ua,commonWeightPartialCost → ub,commonWeightBooleanCost → uc,colorWord_action → ud,booleanOracleState_data → ue,AlphabetStripSchurIndex → uf,swapWireProgram_action → ug,stripStepRowCopySource → ui,prefixPermutation_last → uk,inductionTagSwap_label → uo,finiteRepDecomposition → uq,circuitUnitary_unitary → uu,cellPairWord → uv,StripWeightFactorIndex → uw,injectionOutput → ux,cosetSortedWire → uy,youngEdge_erase_cells → uA,wordCosetFourierFrame → uB,tableauDifferenceWord → uC,stripEndpointRowArray → uD,stableLetterRankEquiv → uE,oneHotOracleSizeBound → uF,involution_equiv_symm → uG,inductionTagSwap_last → uH,flattenedStripWeights → uI,dataSeedDecoderTarget → uJ,appendStripRowTableau → uK,adjacent_positions_ne → uL,youngCharacter → uM,wordEarlier → uN,wordCosetFourierPack → uO,upYoungWireSelection → uQ,uniformMean → uR,tableau_box_le_index → uS,successorWeightWidth → uT,stripSlotWidth → uU,qubits_two_mul → uV,lastTransversal_last → uZ,insertYoungBox → u0,inductionTagSwap_old → u1,fourierOutputAtWidth → u2,dataChoiceWire → u3,cosetCanonicalTarget → u4,canonicalSpechtModel → u6,adjointGate → u7,StripWordPaths → u8,StripChainPeel → u9,youngMatrixAt_entry → u_,xorFirstPermutation → va,splitSelected_apply → vb,nestedRotationAngle → vc,liftWireMatrix_gate → vd,fourMidSumEmbedding → ve,exists_swapLastWord → vf,dataFlagEnvironment → vg,compileReversibleOp → vh,wordCosetSort → vj,oneRowDiagram → vk,wordIsZero → vn,rowStandardTableau → vo,packFour_B → vq,liftWireMatrix_one → vr,intertwinerVectors → vs,finiteWordEncoding → vt,dataHighWordTarget → vu,cosetCanonicalWire → vv,blockRecoverTarget → vw,youngLocalUnitary → vx,vectorMatrixEquiv → vz,switchedWord → vA,successorUpBranch → vB,shapePathEncoding → vC,schurOutputGTWire → vD,rejectionTrialBit → vE,gridHookCountCost → vF,foldl_mapGate_one → vG,edgeAdjacent → vH,dataTableauTarget → vI,cosetRawWire → vJ,blockRecoverInput → vL,TableauSchurIndex → vM,twoGateSelection → vN,sigmaSwap → vO,oneGateSelection → vP,injectionCircuit → vQ,cosetGroupTarget → vS,StripWeightPaths → vU,StripCleanupWire → vV,FourierGridIndex → vW,swapWireProgram → vX,stripLowerNodes → vY,dataValidTarget → vZ,dataShapeTarget → v3,cosetTempTarget → v5,cosetSortTarget → v7,binaryWordEquiv → v8,spechtDim_zero → wb,dataValidInput → wc,cosetRawTarget → wd,wordSortedBit → we,dataValidWire → wh,gridNorth → wk,sigma_coord → wm,oneRowShape → wq,gridWest → wt,mapGate → wx,firstBits → wA,lastBits → wB
open RandomDimReduction.Channel.BooleanPrograms renaming binaryValue → af,HasProgram → aj,constantWord → au,HasPredicateProgram → aA,constantWord_value → bL,arithmeticNatRun → bS,binaryValue_lt → cX,registerValues → dC,binaryValue_natBits → dL,bool_false → dY,predicateBit_true → eC,wordOperationCost → eZ,predicateBit → fc,bool_true → f2,countBits → g8,ThresholdFrame → g9,bitValue → jD,binaryValue_injective → jV,pairWordInput → jY,multiplyRegisterProgram → kq,multiplyRegisterInstruction → kz,bitsEqual_correct → kR,binaryLess → kS,binaryValue_testBit → k1,productBitProgram → mb,denominatorWord → mq,addRegisterInstruction → mN,absoluteDifferenceWord → mO,divisionWordCost → mY,bitsEqual → mZ,thresholdCandidate → m1,addRegisterProgram → nf,padWord → nk,subsetWordMask → oi,divisionOracleCost → oJ,sumBitProgram → o4,unaryCount → pF,complementWord → pZ,thresholdWord → qx,subtractCarry → qz,productWordCost → qL,lookupWord → qV,thresholdCandidateFrame → q0,thresholdStage → rf,subtractWord → ri,partialProduct → rq,multiplyWord → rr,divisionPredicate → rx,productInputBits → rR,divideWord → r0,numeratorWord → r6,addWord → r8,minWord → sX,thresholdJoint → s4,sqrtOracleCost → ta,subsetWordSumCost → tu,productWord → tx,maxWord → tz,arithmeticWordRun → tE,successorLess → tJ,sqrtPredicate → tL,sumInputBits → uh,sqrtWordCost → uj,opValue → um,decodeOneHot → ur,ArithmeticValid → uz,carryOut → u5,bool_prod_eq_true → vK,sqrtWord → wa,subsetWordSum → wg,sumWord → wv,swapWords → wy,fullCarry → wz,Good → wC,fullSum → wD
open RandomDimReduction.Channel.HookContent renaming WordFrame → bG,tableauSortInput → cm,offsetFilling → cH,frameFilling → cI,diagramStableCellIndex → cJ,SlotFrameInput → c9,natNeighbor → du,EntryBounds → eS,frameGrid → eU,FrameEncodesFilling → gq,wordMoveCost → iK,sortedTableauWord → iM,frameWord → jw,sortCellValue → kJ,WeylComparisonInput → k2,StaticContentSlots → lG,wordPointStep → lH,tableauOutputWord → l_,slotOffset → mj,maskedRankOneHot → mW,padTableauPosition → m7,frameOfContent → na,contentFromSlots → ot,FrameEncodesJT → ow,tableauStep → ox,tableauGridCode → oV,maskedEarlier → o7,sortedTableauWordCost → pc,wordTableauOutput → pj,wordTableauAlgorithm → pD,tableauAlgorithm → p6,tableauWeylDataCost → qg,wordTableauCost → qI,wordTableauCell → qJ,wordRightChoice → qK,wordJTStep → qP,wordMove → q_,weylBasePredicate → ra,slotTableauGridOutput → rN,tableauWeylData → sD,wordResetHole → tH,natJTStep → tZ,wordCanStop → uP,offsetState → uW,maskedRankIndicators → uX,maskedRankCost → uY,wordPointCost → vi,incrementWord → vl,decrementWord → vm,wordCellCost → vy,frameHole → vR,wordOutputCost → v9,wordJTCost → v_,slotFrame → wj,slotsInput → wu
open RandomDimReduction.Channel.GaplessSemistandard renaming tableau → e3
open Fintype renaming card → Zaa,equivFin → Zaf,card_fin → Zan,card_prod → ZaL,sum_prod_type → Zbx,card_sum → Zck,sum_sigma → Zcz,card_congr → ZcF,card_fun → Zdp,card_coe → ZdI,card_ne_zero → ZdK,sum_bool → ZdX,card_perm → Zea,card_sigma → Zef,card_bool → ZeH,sum_unique → Zfy,card_le_of_injective → ZfG
open Matrix renaming unitaryGroup → Zab,mul_assoc → Zad,reindex → Zai,kronecker → Zam,mulVec_mulVec → Zap,mul_apply → Zav,one_mul → ZaF,conjTranspose_apply → ZaH,conjTranspose_mul → ZaN,mul_one → ZaO,submatrix_apply → ZaY,single → ZaZ,mulVec_smul → Zba,one_apply → Zbc,blockDiagonal' → Zbq,mulVec_sum → Zbs,mulVec → ZbH,sum_apply → ZbJ,conjTranspose_reindex → ZbK,kroneckerMap_apply → ZbL,one_mulVec → ZbW,reindex_apply → ZbZ,conjTranspose_conjTranspose → Zce,smul_apply → Zcf,star_eq_conjTranspose → Zcv,blockDiagonal'_apply_eq → ZcK,trace_mul_cycle → Zdg,conjTranspose_one → Zdj,mul_kronecker_mul → Zds,blockDiagonal'_apply_ne → Zdt,trace → ZdA,mul_sum → ZdB,mul_smul → ZdC,blockDiagonal → ZdE,vecMulVec → ZdP,of_apply → ZdR,single_apply → ZdS,blockDiagonal'_apply → Zej,map_apply → Zem,conjTranspose_kronecker → Zen,one_apply_eq → Zev,smul_mul → ZeC,zero_apply → ZeE,mulVec_add → ZeK,sum_mul → ZeL,blockDiagonal'_mul → ZeP,star_mulVec → ZeT,dotProduct_mulVec → ZeU,diagonal → ZeX,vecMulVec_apply → ZeY,trace_smul → Zfa,add_mul → Zfe,sub_mul → Zff,trace_sum → Zfk,one_kronecker_one → ZfF,toEuclideanLin_apply → ZfO,isHermitian_conjTranspose_mul_self → Zgk,blockDiagonal'_conjTranspose → Zgn
open Real renaming sqrt → Zac,arctan → ZaW,log → Zbm,sqrt_nonneg → ZbE,sq_sqrt → ZbS,sin → Zcq,norm_eq_abs → ZcD,cos → ZcV,mul_self_sqrt → ZeS,sqrt_zero → ZeZ
open Equiv renaming Perm → Zae,symm_apply_apply → Zah,refl → ZaB,coe_fn_mk → ZaQ,trans_apply → Zbi,apply_symm_apply → Zbu,swap → Zbv,toEmbedding_apply → ZbB,prodCongr → Zcm,ext → ZcU,swap_apply_of_ne_of_ne → ZcY,swap_apply_left → ZdG,refl_apply → ZdU,swap_apply_right → Zec,symm_symm → Zfm,refl_symm → ZfH
open Function renaming update → Zag,update_of_ne → Zax,update_self → ZaK,comp_apply → Zbe,comp_def → ZbR,Injective → Zcd,Surjective → Zdc,Involutive → Zfs,iterate_succ_apply' → Zfv,update_eq_self → ZfT
open Finset renaming sum_congr → Zaj,mem_univ → Zat,mul_sum → ZaM,sum_const_zero → Zbh,sum_eq_single → Zbw,card_le_card → Zby,univ → ZbI,sum_le_sum → ZbV,sum_comm → ZbX,card_univ → ZbY,sum_ite_eq' → Zcg,sum_const → Zci,sum_apply → Zcn,sum_mul → Zct,smul_sum → ZcJ,sum_eq_zero → ZcW,mem_erase → Zdo,card_fin → Zdq,sum_ite_eq → ZdD,mem_filter → ZdF,prod_pos → ZdT,sum_div → Zeb,mul_prod_erase → Zee,card_empty → Zeh,sum_insert → Zey,mem_insert_of_mem → ZeB,sum_subtype → ZeG,prod_congr → ZeJ,single_le_sum → ZeW,induction_on → Zfb,subset_univ → Zfi,card_bij → Zfj,sum_filter → Zfo,sum_subset → Zfp,mem_singleton → Zfq,sum_sub_distrib → Zfr,sum_neg_distrib → ZfM,prod_le_prod → ZfW,eq_of_subset_of_card_le → Zga
open Fin renaming ext → Zak,last → Zal,addCases → Zao,castLE → Zaz,cast → ZaI,addCases_left → ZaS,addCases_right → ZaT,val → ZaV,cases → ZbQ,snoc → Zcy,natAdd_eq_addNat → ZcA,val_castLE → Zdb,val_natAdd → Zdr,elim0 → Zdw,val_last → Zdx,val_cast → ZdL,val_castAdd → Zei,snoc_last → Zeo,snoc_castSucc → Zep,val_castSucc → Zeq,cases_succ → Zeu,cast_refl → ZeO,cases_zero → ZeR,sum_univ_castSucc → ZfN,castSucc_ne_last → ZfX
open Sum renaming inl → Zaq,inr → Zar,elim_inr → ZaP,elim → Zbd,elim_inl → Zbt
open Function.Embedding renaming coeFn_mk → Zas,trans_apply → Zbz,ext → ZbT,prodMap → ZeN,subtype → Zgi
open QAlgorithms renaming traceNorm → Zau,idTensorSuperop → ZdQ
open OAI.Saxl renaming HorizontalStrip → Zaw
open Nat renaming testBit → Zay,zero_le → ZaE,le_of_lt → ZaJ,mod_eq_of_lt → Zbj,succ_le_of_lt → Zbk,mul_comm → Zbn,pow_le_pow_right → Zbo,zero_add → ZbC,mul_le_mul_left → ZbD,add_zero → ZbG,cast_nonneg → ZbU,le_succ → Zch,pow_lt_pow_right → Zcr,add_le_add_left → Zcu,cast_add → Zcw,cast_one → Zcx,mul_le_mul_right → ZcB,sub_le → ZcC,ne_of_gt → ZcG,add_comm → ZcM,div_le_self → ZcN,cast_sub → ZcO,clog → ZcS,lt_succ_self → Zda,add_assoc → Zdd,mul_le_mul → Zdf,lt_two_pow_self → Zdk,cast_mul → Zdn,add_le_add → Zdv,mod_lt → Zdy,mul_zero → Zdz,cast_pow → ZdH,le_add_right → ZdM,le_of_not_gt → ZdN,ne_zero_of_lt → ZdO,pow_le_pow_left → ZdY,factorial_ne_zero → ZdZ,cast_ofNat → Zed,add_le_add_right → Zek,min_le_left → Zel,testBit_eq_false_of_lt → Zer,mod_add_div → Zes,le_pow_clog → ZeM,one_lt_two_pow → ZeQ,factorial_succ → Zfn,strong_induction_on → Zfu,not_lt_zero → ZfC,lt_succ_of_le → ZfD,min_le_right → ZfE,testBit_mul_two_pow → ZfL,clog_le_of_le_pow → ZfY,clog_mono_right → Zge,mul_self_le_mul_self → Zgg
open Prod renaming ext → ZaA,fst → ZaU,snd → Zbb
open Subtype renaming ext → ZaC
open List renaming length_cons → ZaD,length_nil → Zbp,ofFn → ZbF,prod_nil → ZbN,length_append → ZbP,mem_cons → Zca,prod_cons → Zcc,not_mem_nil → Zcj,map_cons → ZcE,foldl_cons → ZcL,length_map → ZcQ,foldl_append → Zde,prod_append → Zdm,length_ofFn → ZdW,map_ofFn → Zet,foldl_nil → Zez,finRange → ZeA,prod_singleton → ZeF,getD_eq_default → Zfd,length_reverse → Zfh,ofFn_zero → Zfz,ofFn_succ' → ZfA,concat_eq_append → ZfB,length_singleton → ZfJ,get_eq_getElem → ZfK,mem_cons_of_mem → ZfS,length_finRange → Zgd
open Bool renaming xor → ZaG,false_eq_true → Zbf,false_xor → ZbO,xor_false → ZdV
open QAlgorithms.Schur renaming spechtCharacter → ZaR,tensorPermutation → Zcp,isotypicProjector → ZcT,Partition → Zfx
open ENNReal renaming ofReal → ZaX,ofReal_le_ofReal → ZcP
open Ne renaming symm → Zbg
open WildeQIT.EntBreaking renaming IsQuantumChannel → Zbl
open WildeQIT renaming partialTraceRight → Zbr
open Submonoid renaming coe_mul → ZbA,coe_one → Zdl
open Prod.mk renaming injEq → ZbM
open False renaming elim → Zcb
open QAlgorithms.Papers.Independent.Renew46.P26 renaming prefixEmbedding → Zcl
open Pi renaming smul_apply → Zco
open Complex renaming star_def → Zcs,ofReal_mul → ZcZ,conj_ofReal → Zdi,ofReal_one → Zeg,norm_real → Zew,ofReal_zero → ZeI,re_sum → ZeV,normSq_nonneg → Zfg,ofReal_sub → Zfl,normSq_eq_conj_mul_self → ZfQ
open YoungDiagram renaming ext → ZcH,cells_bot → ZdJ,mem_iff_lt_rowLen → Zft
open Sigma renaming fst → ZcI
open Subsingleton renaming elim → ZcR
open Unitary renaming coe_star → ZcX,star_eq_inv → Zgb
open EuclideanSpace renaming single → Zdh,single_apply → ZfP,inner_eq_star_dotProduct → Zgj
open Classical renaming decEq → Zdu,propDecidable → ZfI
open QAlgorithms.Entanglement renaming IsCompletelyPositive → Zex
open KWSpectrum.Estimator renaming eq_2_4_projections → ZeD
open QAlgorithms.Papers.Independent.Next46.P26 renaming hookProduct → Zfc,hook → ZfU
open Equiv.Perm renaming mul_apply → Zfw,viaEmbeddingHom → ZfV,viaEmbedding_apply → Zgf,viaEmbedding_apply_of_notMem → Zgo
open LinearMap renaming sum_apply → ZfR
open Polynomial renaming eval_sub → ZfZ,natDegree_finsetProd_X_sub_C_eq_card → Zgl,prod_X_sub_C_coeff_card_pred → Zgm
open Int renaming toNat_of_nonneg → Zgc
open OneMemClass renaming coe_one → Zgh
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
section
set_option maxHeartbeats 1000000
open BooleanPrograms
lemma J7 (b:ℕ):(es b).length=21:=rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma K_ {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e:a ≃ b) (U:Zab a ℂ):
    (py e U:Op b)=Zai e e (U:Op a):=rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
lemma Vg {k w:ℕ} (e:Fin k ↪ Fin w):fv e 0=0:=rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms GTAlternating.Bases
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false
section
open QAlgorithms Classical
open scoped BigOperators
namespace BooleanPrograms
lemma TN (xs:List Bool) (gs:List BoolGate):
    (values xs gs).length=xs.length + gs.length:=by
  induction gs generalizing xs with
  | nil=> simp [values]
  | cons g gs ih=> simpa [values,ZcL,Zdd,Nat.add_left_comm,ZcM] using ih (xs ++ [g.value xs])
lemma XV (xs:List Bool) (gs:List BoolGate) {i:ℕ} (hi:i < xs.length):
    (values xs gs).getD i false=xs.getD i false:=by
  induction gs generalizing xs with
  | nil=> rfl
  | cons g gs ih=>
    change (values (xs ++ [g.value xs]) gs).getD i false=_
    rw [ih (xs ++ [g.value xs]) (by simp only [ZbP,ZfJ]; omega)]
    exact List.getD_append xs _ false i hi
lemma Zz {N:ℕ} {gs hs:List BoolGate}
    (hg:wC N gs) (hh:wC (N + gs.length) hs):wC N (gs ++ hs):=by
  intro k
  by_cases h:k.val < gs.length
  · simpa [ZfK,List.getElem_append_left h] using hg ⟨k,h⟩
  · have hk:k.val - gs.length < hs.length:=by simpa using (show k.val - gs.length < hs.length by have:=k.isLt; simp only [ZbP] at this; omega)
    simpa [ZfK,List.getElem_append_right (ZdN h),
      show N + gs.length + (k.val - gs.length)=N + k.val by omega] using hh ⟨k.val - gs.length,hk⟩
lemma aaf {ι κ:Type} (p:Program ι κ) (N:ℕ) (env:ι → ℕ)
    (he:∀ i,env i < N):
    let z:=p.compile N env
    z.1.length=p.cost ∧ wC N z.1 ∧ (∀ i,z.2 i < N + z.1.length) ∧
    ∀ xs:List Bool,xs.length=N → ∀ i,
      (values xs z.1).getD (z.2 i) false=p.value (fun j=> xs.getD (env j) false) i:=by
  induction p generalizing N with
  | wire f=> simp [Program.compile,Program.cost,wC,values,Program.value,he]
  | gate op a b=>
    refine ⟨rfl,?_,?_,?_⟩
    · change wC N [⟨op,env a,env b⟩]
      intro k
      have hk:k.val=0:=by have h:=k.isLt; change k.val < 1 at h; omega
      simpa [ZfK,hk] using And.intro (he a) (Or.inr (he b):op=BoolOp.not ∨ env b < N)
    · intro i; simp [Program.compile]
    · intro xs hx i
      simp [Program.compile,values,Program.value,BoolGate.value,um,hx,
        List.getD_eq_getElem?_getD]
      cases op <;> simp
  | @pair ι κ τ p q ihp ihq=>
    obtain ⟨hp,hgp,hop,hvp⟩:=ihp N env he
    obtain ⟨hq,hgq,hoq,hvq⟩:=ihq (N + (p.compile N env).1.length) env (fun i=> by have:=he i; omega)
    refine ⟨by simp only [Program.compile,Program.cost,ZbP]; rw [hq,hp],Zz hgp hgq,?_,?_⟩
    · intro i; cases i with
      | inl i=> simpa [Program.compile,Zdd] using (Nat.lt_add_right (q.compile (N + (p.compile N env).1.length) env).1.length (hop i))
      | inr i=> simpa [Program.compile,Zdd] using hoq i
    · intro xs hx i
      cases i with
      | inl i=>
        change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) env).1)).getD _ false=_
        simp only [values,Zde]
        change (values (values xs (p.compile N env).1) _).getD _ false=_
        rw [XV _ _ (by rw [TN,hx]; exact hop i)]
        exact hvp xs hx i
      | inr i=>
        change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) env).1)).getD _ false=_
        simp only [values,Zde]
        change (values (values xs (p.compile N env).1) _).getD _ false=_
        simp only [Program.compile,Program.value,ZaP]
        rw [hvq _ (by rw [TN,hx])]
        congr 1
        funext j; exact XV xs _ (hx ▸ he j)
  | @comp ι κ τ p q ihp ihq=>
    obtain ⟨hp,hgp,hop,hvp⟩:=ihp N env he
    obtain ⟨hq,hgq,hoq,hvq⟩:=ihq (N + (p.compile N env).1.length) (p.compile N env).2 hop
    refine ⟨by simp only [Program.compile,Program.cost,ZbP]; rw [hq,hp],Zz hgp hgq,
      by simpa [Program.compile,Zdd] using hoq,?_⟩
    intro xs hx i
    change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) (p.compile N env).2).1)).getD _ false=_
    simp only [values,Zde]
    change (values (values xs (p.compile N env).1) _).getD _ false=_
    simp only [Program.compile,Program.value]
    rw [hvq _ (by rw [TN,hx])]
    congr 1
    funext j; exact hvp xs hx j
lemma hp_wire {ι κ:Type} (f:κ → ι):aj (fun x=> x ∘ f) 0:=
  ⟨.wire f,rfl,le_rfl⟩
lemma hp_comp {ι κ τ:Type} {f:(ι → Bool) → κ → Bool} {g:(κ → Bool) → τ → Bool}
    {a b:ℕ} (hf:aj f a) (hg:aj g b):aj (fun x=> g (f x)) (a+b):=by
  obtain ⟨p,rfl,hp⟩:=hf; obtain ⟨q,rfl,hq⟩:=hg
  exact ⟨.comp p q,rfl,Zdv hp hq⟩
lemma xi {ι κ τ:Type} {f:(ι → Bool) → κ → Bool} {g:(ι → Bool) → τ → Bool}
    {a b:ℕ} (hf:aj f a) (hg:aj g b):
    aj (fun x=> Zbd (f x) (g x)) (a+b):=by
  obtain ⟨p,rfl,hp⟩:=hf; obtain ⟨q,rfl,hq⟩:=hg
  exact ⟨.pair p q,rfl,Zdv hp hq⟩
lemma hp_mono {ι κ:Type} {f:(ι → Bool) → κ → Bool} {a b:ℕ}
    (hf:aj f a) (h:a ≤ b):aj f b:=by
  obtain ⟨p,hp,hc⟩:=hf; exact ⟨p,hp,hc.trans h⟩
lemma hp_map {ι κ τ:Type} {f:(ι → Bool) → κ → Bool} {a:ℕ}
    (hf:aj f a) (g:τ → κ):aj (fun x=> f x ∘ g) a:=by
  simpa using hp_comp hf (hp_wire g)
lemma aax {ι:Type} (op:BoolOp) (a b:ι):
    aj (fun x (_:Unit)=> um op (x a) (x b)) 1:=
  ⟨.gate op a b,rfl,le_rfl⟩
lemma hp_scalar_op {ι:Type} {f g:(ι → Bool) → Unit → Bool} {a b:ℕ}
    (hf:aj f a) (hg:aj g b) (op:BoolOp):
    aj (fun x (_:Unit)=> um op (f x ()) (g x ())) (a+b+1):=by
  exact hp_comp (xi hf hg) (aax op (Zaq ()) (Zar ()))
lemma hp_neg {ι:Type} {f:(ι → Bool) → Unit → Bool} {a:ℕ}
    (hf:aj f a):aj (fun x (_:Unit)=> !(f x ())) (a+1):=by
  exact hp_comp hf (aax .not () ())
lemma hp_mul {ι:Type} {f g:(ι → Bool) → Unit → Bool} {a b:ℕ}
    (hf:aj f a) (hg:aj g b):
    aj (fun x (_:Unit)=> f x () * g x ()) (a+b+1):=
  hp_scalar_op hf hg .and
lemma Q0 {ι:Type} (a b:ι):
    aj (fun x (_:Unit)=> x a + x b) 4:=by
  have ho:=aax (ι:=ι) .or a b
  have ha:=aax (ι:=ι) .and a b
  have h:=hp_mul ho (hp_neg ha)
  convert h using 1
  funext x u; cases x a <;> cases x b <;> rfl
lemma ZN {ι:Type} {f g:(ι → Bool) → Unit → Bool} {a b:ℕ}
    (hf:aj f a) (hg:aj g b):
    aj (fun x (_:Unit)=> f x () + g x ()) (a+b+4):=
  hp_comp (xi hf hg) (Q0 (Zaq ()) (Zar ()))
lemma hp_const {ι:Type} (i:ι) (b:Bool):
    aj (fun _:ι → Bool=> fun _:Unit=> b) 3:=by
  have hx:=hp_wire (fun _:Unit=> i)
  have hn:=hp_neg hx
  cases b with
  | false=>
    have h:=hp_mono (hp_mul hx hn) (by decide:0+(0+1)+1 ≤ 3)
    convert h using 1
    funext x u; dsimp [um]; cases x i <;> rfl
  | true=>
    have h:=hp_mono (hp_scalar_op hx hn .or) (by decide:0+(0+1)+1 ≤ 3)
    convert h using 1
    funext x u; dsimp [um]; cases x i <;> rfl
lemma x8 {ι:Type} {n s:ℕ} (f:(ι → Bool) → Fin n → Bool)
    (h:∀ j,aj (fun x (_:Unit)=> f x j) s):aj f (n*s):=by
  induction n with
  | zero=> exact ⟨.wire Zdw,by funext x j; exact j.elim0,ZaE _⟩
  | succ n ih=>
    have ht:=ih (fun x j=> f x j.succ) (fun j=> h j.succ)
    have hp:=xi (h 0) ht
    have hm:=hp_map hp (ZbQ (Zaq ()) Zar)
    convert hp_mono hm (by nlinarith:s+n*s ≤ (n+1)*s) using 1
    funext x j; refine ZbQ ?_ (fun j=> ?_) j <;> rfl
lemma wF {ι κ:Type} [Fintype κ] {s:ℕ}
    (f:(ι → Bool) → κ → Bool) (h:∀ j,aj (fun x (_:Unit)=> f x j) s):
    aj f (Zaa κ*s):=by
  have ht:=x8 (fun x j=> f x ((Zaf κ).symm j)) (fun j=> h _)
  convert hp_map ht (Zaf κ) using 1
  funext x j; simp
lemma aaM {ι:Type} (i:ι) {n s:ℕ}
    (f:(ι → Bool) → Fin n → Bool)
    (h:∀ j,aj (fun x (_:Unit)=> f x j) s):
    aj (fun x (_:Unit)=> ∑ j,f x j) (n*(s+4)+3):=by
  induction n with
  | zero=> simpa using hp_const i false
  | succ n ih=>
    have ht:=ih (fun x j=> f x j.succ) (fun j=> h j.succ)
    have hp:=ZN (h 0) ht
    convert hp_mono hp (by nlinarith:s+(n*(s+4)+3)+4 ≤ (n+1)*(s+4)+3) using 1
    funext x u; simp [Fin.sum_univ_succ]
lemma aam {ι:Type} (i:ι) {n s:ℕ}
    (f:(ι → Bool) → Fin n → Bool)
    (h:∀ j,aj (fun x (_:Unit)=> f x j) s):
    aj (fun x (_:Unit)=> ∏ j,f x j) (n*(s+1)+3):=by
  induction n with
  | zero=> simpa using hp_const i true
  | succ n ih=>
    have ht:=ih (fun x j=> f x j.succ) (fun j=> h j.succ)
    have hp:=hp_mul (h 0) ht
    convert hp_mono hp (by nlinarith:s+(n*(s+1)+3)+1 ≤ (n+1)*(s+1)+3) using 1
    funext x u; simp [Fin.prod_univ_succ]
lemma OZ {N M s:ℕ} {f:(Fin N → Bool) → Fin M → Bool}
    (hf:aj f s):
    ∃ G:BoolCircuit N M,G.WellFormed ∧ G.size ≤ s ∧ G.eval=f:=by
  obtain ⟨p,hp,hc⟩:=hf
  let z:=p.compile N ZaV
  obtain ⟨hz,hg,ho,hv⟩:=aaf p N ZaV (fun i=> i.isLt)
  refine ⟨⟨z.1,z.2⟩,⟨hg,ho⟩,?_,?_⟩
  · change z.1.length ≤ s; exact hz.trans_le hc
  · funext x j
    change (values (ZbF x) z.1).getD (z.2 j) false=f x j
    rw [hv _ (by simp)]
    have hx:(fun i:Fin N=> (ZbF x).getD i.val false)=x:=by
      funext i; simp [i.isLt]
    rw [hx,hp]
end BooleanPrograms
end
attribute [-simp] RandomDimReduction.Channel.BooleanPrograms.bool_false RandomDimReduction.Channel.BooleanPrograms.bool_true
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma xb {q:ℕ} (x y:Fin q → Bool):
    kS x y=true ↔ af x < af y:=by
  induction q with
  | zero=> simp [kS,af]
  | succ q ih=>
    have hx:=cX (fun i=> x i.castSucc)
    have hy:=cX (fun i=> y i.castSucc)
    have hh:=ih (fun i=> x i.castSucc) (fun i=> y i.castSucc)
    change (((!x (Zal q)) && y (Zal q)) ||
      ((!(ZaG (x (Zal q)) (y (Zal q)))) &&
        kS (fun i=> x i.castSucc) (fun i=> y i.castSucc)))=true ↔
      (if x (Zal q) then 2^q else 0)+af (fun i=> x i.castSucc) <
        (if y (Zal q) then 2^q else 0)+af (fun i=> y i.castSucc)
    cases ha:x (Zal q) <;> cases hb:y (Zal q) <;>
      simp [ha,hb,hh] <;> omega
lemma yQ {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aj (fun x (_:Unit)=> kS (fun j=> x (a j)) (fun j=> x (b j))) (11*q+3):=by
  induction q with
  | zero=> simpa [kS] using hp_const i₀ false
  | succ q ih=>
    have hlo:=ih (fun i=> a i.castSucc) (fun i=> b i.castSucc)
    have hna:=hp_neg (hp_wire (fun _:Unit=> a (Zal q)))
    have hhi:=hp_mul hna (hp_wire (fun _:Unit=> b (Zal q)))
    have heq:=hp_neg (Q0 (a (Zal q)) (b (Zal q)))
    have hsame:=hp_mul heq hlo
    have hor:=hp_scalar_op hhi hsame .or
    apply hp_mono (a:=((0+1)+0+1)+((4+1)+(11*q+3)+1)+1) _ (by omega)
    convert hor using 1
    funext x u
    rfl
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma YM (a b c:Bool):
    jD (wD a b c)+2*jD (wz a b c)=jD a+jD b+jD c:=by
  cases a <;> cases b <;> cases c <;> decide
lemma PN {q:ℕ} (a b:Fin q → Bool) (c:Bool):
    af (r8 a b c)+2^q*jD (u5 a b c)=
      af a+af b+jD c:=by
  induction q with
  | zero=> simp [af,u5]
  | succ q ih=>
    have hlo:=ih (fun j=> a j.castSucc) (fun j=> b j.castSucc)
    have hhi:=YM (a (Zal q)) (b (Zal q))
      (u5 (fun j=> a j.castSucc) (fun j=> b j.castSucc) c)
    have hb (z:Bool):(if z then 2^q else 0)=2^q*jD z:=by cases z <;> simp [jD]
    simp only [af,r8,Zeo,Zep,u5,hb,pow_succ]
    have hw:=congrArg (fun z:ℕ=> 2^q*z) hhi
    nlinarith only [hlo,hw]
lemma Z8 {ι:Type} {f g h:(ι → Bool) → Unit → Bool} {a b c:ℕ}
    (hf:aj f a) (hg:aj g b) (hh:aj h c):
    aj (fun x (_:Unit)=> wz (f x ()) (g x ()) (h x ())) (2*a+2*b+c+4):=by
  have hab:=hp_mul hf hg
  have hor:=hp_scalar_op hf hg .or
  have htail:=hp_mul hor hh
  have H:=hp_scalar_op hab htail .or
  convert H using 1 <;> first | rfl | omega
lemma aaA {ι:Type} {f g h:(ι → Bool) → Unit → Bool} {a b c:ℕ}
    (hf:aj f a) (hg:aj g b) (hh:aj h c):
    aj (fun x (_:Unit)=> wD (f x ()) (g x ()) (h x ())) (a+b+c+8):=by
  have H:=ZN (ZN hf hg) hh
  convert H using 1
  · rfl
  · omega
lemma aao {ι:Type} {q:ℕ} (a b:Fin q → ι) (c:ι):
    aj (fun x (_:Unit)=> u5 (fun j=> x (a j)) (fun j=> x (b j)) (x c)) (4*q):=by
  induction q with
  | zero=> exact hp_wire (fun _=> c)
  | succ q ih=>
    have hlo:=ih (fun j=> a j.castSucc) (fun j=> b j.castSucc)
    have H:=Z8 (hp_wire (fun _:Unit=> a (Zal q)))
      (hp_wire (fun _:Unit=> b (Zal q))) hlo
    convert H using 1 <;> first | rfl | omega
lemma aaB {ι:Type} {q:ℕ} (a b:Fin q → ι) (c:ι):
    aj (fun x=> r8 (fun j=> x (a j)) (fun j=> x (b j)) (x c)) (2*q^2+6*q):=by
  induction q with
  | zero=>
    convert hp_wire (fun j:Fin 0=> j.elim0) using 1 <;> simp
  | succ q ih=>
    have hlo:=ih (fun j=> a j.castSucc) (fun j=> b j.castSucc)
    have hc:=aao (fun j=> a j.castSucc) (fun j=> b j.castSucc) c
    have hhi:=aaA (hp_wire (fun _:Unit=> a (Zal q)))
      (hp_wire (fun _:Unit=> b (Zal q))) hc
    have H:=hp_map (xi hlo hhi) (fun j:Fin (q+1)=>
      if h:j.val < q then Zaq (⟨j.val,h⟩:Fin q) else Zar ())
    convert H using 1
    · funext x j
      dsimp only [Zbe]
      by_cases hj:j.val < q
      · let k:Fin q:=⟨j.val,hj⟩
        have he:j=k.castSucc:=Zak rfl
        simp only [he,r8,Zep,Zeq,dif_pos k.isLt,Zbt,Zbe]
      · have he:j=Zal q:=by
          apply Zak
          change j.val=q
          have:=j.isLt
          omega
        simp only [he,r8,Zeo,Zdx,dif_neg (Nat.lt_irrefl q),ZaP,Zbe]
    · ring
lemma FZ {q:ℕ} (a b:Fin q → Bool) (c:Bool):
    af (r8 a b c)=(af a+af b+jD c) % 2^q:=by
  calc
    _=(af (r8 a b c)+2^q*jD (u5 a b c)) % 2^q:=by
      simp [Nat.add_mod,Zbj (cX (r8 a b c))]
    _=_:=congrArg (fun z:ℕ=> z % 2^q) (PN a b c)
lemma xk {ι:Type} {q:ℕ}
    {f g:(ι → Bool) → Fin q → Bool} {h:(ι → Bool) → Unit → Bool} {a b c:ℕ}
    (hf:aj f a) (hg:aj g b) (hh:aj h c):
    aj (fun x=> r8 (f x) (g x) (h x ())) (a+b+c+2*q^2+6*q):=by
  have H:=hp_comp (xi hf (xi hg hh))
    (aaB (fun j:Fin q=> Zaq j)
      (fun j:Fin q=> Zar (Zaq j)) (Zar (Zar ())))
  convert H using 1 <;> first | rfl | omega
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma xu (q:ℕ):af (fun _:Fin q=> false)=0:=by
  induction q with
  | zero=> rfl
  | succ q ih=> simp only [af,Zbf,if_false,zero_add,ih]
lemma WJ {q:ℕ} (r:ℕ) (a:Fin q → Bool) (b:Bool) (k:ℕ):
    af (rq r a b k)=(if b then af a*2^k else 0) % 2^r:=by
  cases b
  · change af (fun _:Fin r=> false)=0
    exact xu r
  · change af (fun j:Fin r=> Zay (af a*2^k) j.val)=_
    have hb:(fun j:Fin r=> Zay ((af a*2^k) % 2^r) j.val)=
        (fun j:Fin r=> Zay (af a*2^k) j.val):=by
      funext j
      simp [Nat.testBit_mod_two_pow,j.isLt]
    rw [← hb,dL (Zdy _ (by positivity))]
    simp
lemma YJ {ι:Type} (i₀:ι) {q r:ℕ} (a:Fin q → ι) (b:ι) (k:ℕ):
    aj (fun x=> rq r (fun j=> x (a j)) (x b) k) (3*r):=by
  rw [Zbn 3 r]
  apply x8
  intro j
  by_cases hkj:k ≤ j.val
  · by_cases hq:j.val-k < q
    · let l:Fin q:=⟨j.val-k,hq⟩
      have H:=hp_mono (aax (ι:=ι) .and b (a l)) (by decide:1 ≤ 3)
      convert H using 1
      funext x u
      have hb:=k1 (fun i=> x (a i)) l
      have hb':Zay (af (fun i=> x (a i))) (j.val-k)=x (a l):=hb
      cases hx:x b <;> simp [rq,hx,ZfL,hkj,hb',um]
    · have H:=hp_const i₀ false
      convert H using 1
      funext x u
      have hb:Zay (af (fun i=> x (a i))) (j.val-k)=false:=
        Zer ((cX _).trans_le
          (Zbo (by decide) (ZdN hq)))
      cases hx:x b <;> simp [rq,hx,ZfL,hkj,hb]
  · have H:=hp_const i₀ false
    convert H using 1
    funext x u
    cases hx:x b <;> simp [rq,hx,ZfL,hkj]
lemma QX {p q:ℕ} (r:ℕ) (a:Fin q → Bool) (b:Fin p → Bool):
    af (rr r a b)=(af a*af b) % 2^r:=by
  induction p with
  | zero=> simp only [rr,af,xu,Zdz,Nat.zero_mod]
  | succ p ih=>
    simp only [rr,FZ,ih,WJ,jD,Zbf,
      if_false,ZbG,af]
    cases hb:b (Zal p) <;>
      simp [hb,Nat.mul_add,Nat.add_mod,ZcM]
lemma Pe {ι:Type} (i₀:ι) {p q r:ℕ} (a:Fin q → ι) (b:Fin p → ι):
    aj (fun x=> rr r (fun j=> x (a j)) (fun j=> x (b j)))
      (p*(2*r^2+9*r+3)+3*r):=by
  induction p with
  | zero=>
    have H:=x8 (fun _:ι → Bool=> fun _:Fin r=> false) (fun _=> hp_const i₀ false)
    simpa only [rr,Nat.zero_mul,ZbC,Zbn r 3] using H
  | succ p ih=>
    have hlo:=ih (fun j=> b j.castSucc)
    have hhi:=YJ (r:=r) i₀ a (b (Zal p)) p
    have H:=xk hlo hhi (hp_const i₀ false)
    convert H using 1 <;> first | rfl | ring
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Bc (r N:ℕ):
    af (fun j:Fin r=> Zay N j.val)=N % 2^r:=by
  have hb:(fun j:Fin r=> Zay (N % 2^r) j.val)=
      (fun j:Fin r=> Zay N j.val):=by
    funext j
    simp [Nat.testBit_mod_two_pow,j.isLt]
  rw [← hb,dL (Zdy _ (by positivity))]
lemma padWord_value {q:ℕ} (r:ℕ) (hr:q ≤ r) (a:Fin q → Bool):
    af (nk r a)=af a:=by
  change af (fun j:Fin r=> Zay (af a) j.val)=_
  rw [Bc,Zbj]
  exact (cX a).trans_le (Zbo (by decide) hr)
lemma hp_value_testBit {ι:Type} (i₀:ι) {q:ℕ} (a:Fin q → ι) (j:ℕ):
    aj (fun x (_:Unit)=> Zay (af (fun i=> x (a i))) j) 3:=by
  by_cases hj:j < q
  · have H:=hp_mono (hp_wire (fun _:Unit=> a ⟨j,hj⟩)) (by decide:0 ≤ 3)
    convert H using 1
    funext x u
    exact k1 _ ⟨j,hj⟩
  · have H:=hp_const i₀ false
    convert H using 1
    funext x u
    exact Zer ((cX _).trans_le
      (Zbo (by decide) (ZdN hj)))
lemma hp_padWord {ι:Type} (i₀:ι) {q r:ℕ} (a:Fin q → ι):
    aj (fun x=> nk r (fun j=> x (a j))) (3*r):=by
  have H:=x8 (fun x (j:Fin r)=> Zay (af (fun i=> x (a i))) j.val)
    (fun j=> hp_value_testBit i₀ a j.val)
  convert H using 1 <;> first | rfl | omega
lemma QY {p q r:ℕ} (hr:q+p ≤ r) (a:Fin q → Bool) (b:Fin p → Bool):
    af (rr r a b)=af a*af b:=by
  rw [QX,Zbj]
  by_cases ha0:af a=0
  · simp only [ha0,Nat.zero_mul]
    positivity
  · have hp:=Nat.mul_lt_mul_of_pos_left (cX b) (Nat.pos_of_ne_zero ha0)
    have hq:=ZcB (2^p) (ZaJ (cX a))
    have h:=hp.trans_le hq
    rw [← pow_add] at h
    exact h.trans_le (Zbo (by decide) hr)
lemma Jz {q:ℕ} (a b:Fin q → Bool):
    (!binaryLess a b)=true ↔ af b ≤ af a:=by
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,xb,not_lt]
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma SA {q:ℕ} (b:ℕ) (hb:b < q) (x:Fin q → Bool)
    (hx:af x+2^b < 2^q):
    af (m1 b x)=af x+2^b:=by
  have hp:2^b < 2^q:=Zcr (by decide) hb
  rw [m1,FZ,dL hp]
  simp only [jD,Zbf,if_false,ZbG,Zbj hx]
lemma VH {q:ℕ} (b:ℕ) (hb:b ≤ q) (P:(Fin q → Bool) → Bool)
    (x:Fin q → Bool) (target:ℕ)
    (hP:∀ y,P y=true ↔ af y ≤ target)
    (hlo:af x ≤ target) (hhi:target < af x+2^b)
    (hfit:af x+2^b ≤ 2^q):af (qx b P x)=target:=by
  induction b generalizing x with
  | zero=> simp only [qx];simp only [pow_zero] at hhi;omega
  | succ b ih=>
    have hpow:0 < 2^b:=by positivity
    have hc:af (m1 b x)=af x+2^b:=by
      apply SA b (by omega)
      rw [pow_succ] at hfit
      omega
    rw [qx]
    by_cases hm:P (m1 b x)=true
    · rw [if_pos hm]
      apply ih (by omega) _ ((hP _).mp hm)
      · rw [hc,pow_succ] at *
        omega
      · rw [hc,pow_succ] at *
        omega
    · rw [if_neg hm]
      apply ih (by omega) x hlo
      · have hn:¬af (m1 b x) ≤ target:=fun h=> hm ((hP _).mpr h)
        rw [hc] at hn
        omega
      · rw [pow_succ] at hfit
        omega
lemma Du {q:ℕ} (P:(Fin q → Bool) → Bool) (target:ℕ)
    (hP:∀ y,P y=true ↔ af y ≤ target) (ht:target < 2^q):
    af (qx q P (fun _=> false))=target:=by
  apply VH q le_rfl P _ target hP
  · rw [xu]
    omega
  · simpa only [xu,ZbC] using ht
  · simp only [xu,ZbC,le_refl]
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Wl {ι:Type} (c a b:ι):
    aj (fun x (_:Unit)=> if x c then x a else x b) 4:=by
  have ha:=aax (ι:=ι) .and c a
  have hn:=hp_neg (hp_wire (fun _:Unit=> c))
  have hb:=hp_mul hn (hp_wire (fun _:Unit=> b))
  have H:=hp_scalar_op ha hb .or
  convert H using 1
  funext x u
  cases hx:x c <;> cases ha':x a <;> cases hb':x b
  <;> simp only [hx,ha',hb',um,Zbe] <;> rfl
lemma Qp {ι:Type} {q:ℕ} (i₀:g9 ι q) (b:ℕ):
    aj (@q0 ι q b) (2*q^2+9*q+3):=by
  have hconst:=x8 (fun _:(g9 ι q → Bool)=>
    fun j:Fin q=> Zay (2^b) j.val) (fun j=> hp_const i₀ _)
  have hc:=xk (hp_wire Zar) hconst (hp_const i₀ false)
  have H:=xi (hp_wire Zaq) hc
  convert H using 1 <;> first | rfl | omega
lemma YG {ι:Type} [Fintype ι] {q s:ℕ} (i₀:g9 ι q)
    (P:(g9 ι q → Bool) → Bool)
    (hP:aj (fun z (_:Unit)=> P z) s) (b:ℕ):
    aj (rf b P) (2*q^2+9*q+3+s+4*(Zaa ι+q)):=by
  let F:=g9 ι q
  let B:=Sum F F
  let Z:=Sum B Unit
  have hc:=xi (hp_wire (id:F → F)) (Qp i₀ b)
  have hp:=hp_comp (hp_wire (Zar:F → B)) hP
  have hb:=hp_comp hc (xi (hp_wire (id:B → B)) hp)
  let out:(Z → Bool) → F → Bool:=fun z a=>
    match a with
    | Zaq i=> z (Zaq (Zaq (Zaq i)))
    | Zar j=> if z (Zar ()) then z (Zaq (Zar (Zar j)))
        else z (Zaq (Zaq (Zar j)))
  have hout:aj out (4*(Zaa ι+q)):=by
    have H (a:F):aj (fun z (_:Unit)=> out z a) 4:=by
      cases a with
      | inl i=> exact hp_mono (hp_wire (fun _:Unit=> Zaq (Zaq (Zaq i)))) (by decide)
      | inr j=>
        exact Wl (Zar ()) (Zaq (Zar (Zar j))) (Zaq (Zaq (Zar j)))
    have H':=wF out H
    simpa only [F,Z,B,g9,Zck,Zan,Zbn] using H'
  have H:=hp_comp hb hout
  convert H using 1
  · funext z a
    cases a <;> rfl
  · omega
lemma Ta {ι:Type} [Fintype ι] {q s:ℕ} (i₀:g9 ι q)
    (P:(g9 ι q → Bool) → Bool)
    (hP:aj (fun z (_:Unit)=> P z) s) (b:ℕ):
    aj (s4 b P) (b*(2*q^2+9*q+3+s+4*(Zaa ι+q))):=by
  induction b with
  | zero=> simpa only [s4,Nat.zero_mul,ZbR,id_eq] using hp_wire (id:g9 ι q → g9 ι q)
  | succ b ih=>
    have H:=hp_comp (YG i₀ P hP b) ih
    convert H using 1 <;> first | rfl | ring
lemma OE {ι:Type} {q:ℕ} (b:ℕ)
    (P:(g9 ι q → Bool) → Bool) (z:g9 ι q → Bool):
    (fun j=> s4 b P z (Zar j))=
      qx b (fun v=> P (Zbd (fun i=> z (Zaq i)) v))
        (fun j=> z (Zar j)):=by
  induction b generalizing z with
  | zero=> rfl
  | succ b ih=>
    rw [s4,ih,qx]
    have aaa:(fun i=> rf b P z (Zaq i))=(fun i=> z (Zaq i)):=rfl
    rw [aaa]
    have ab0:(fun j=> rf b P z (Zar j))=
        if P (q0 b z) then m1 b (fun j=> z (Zar j))
        else (fun j=> z (Zar j)):=by
      funext j
      by_cases h:P (q0 b z)=true
      · simp only [rf,ZaP,if_pos h]
      · simp only [rf,ZaP,if_neg h]
    rw [ab0]
    rfl
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma R3 {q:ℕ} (x:Fin (2*q) → Bool) (v:Fin q → Bool)
    (hD:0 < af (mq x)):
    rx (Zbd x v)=true ↔
      af v ≤ af (r6 x)/af (mq x):=by
  unfold rx
  rw [Jz,padWord_value (2*q) (by omega),QY (by omega:q+q ≤ 2*q)]
  exact (Nat.le_div_iff_mul_le hD).symm
lemma W0 (q:ℕ) (hq:0 < q):
    aj (fun z (_:Unit)=> @rx q z) (oJ q):=by
  let F:=g9 (Fin (2*q)) q
  let i₀:F:=Zar ⟨0,hq⟩
  let N:Fin q → F:=fun j=> Zaq ⟨j.val,by have:=j.isLt;omega⟩
  let D:Fin q → F:=fun j=> Zaq ⟨q+j.val,by have:=j.isLt;omega⟩
  let G:Fin q → F:=Zar
  have hN:=hp_padWord (r:=2*q) i₀ N
  have hM:=Pe (r:=2*q) i₀ G D
  let j₀:Sum (Fin (2*q)) (Fin (2*q)):=Zaq ⟨0,by omega⟩
  have hLess:=hp_comp (xi hN hM) (yQ j₀ Zaq Zar)
  have H:=hp_neg hLess
  convert H using 1 <;> first | rfl | dsimp only [oJ];omega
lemma Q7 {q:ℕ} (x:Fin (2*q) → Bool)
    (hD:0 < af (mq x)):
    af (r0 x)=af (r6 x)/af (mq x):=by
  unfold r0
  rw [OE]
  apply Du
  · intro v
    exact R3 x v hD
  · exact (ZcN _ _).trans_lt (cX (r6 x))
lemma ZX (q:ℕ) (hq:0 < q):
    aj (@r0 q) (mY q):=by
  let i₀:Fin (2*q):=⟨0,by omega⟩
  have hzero:=x8 (fun _:(Fin (2*q) → Bool)=> fun _:Fin q=> false)
    (fun _=> hp_const i₀ false)
  have hinit:=xi (hp_wire (id:Fin (2*q) → Fin (2*q))) hzero
  have hsearch:=Ta (Zar (⟨0,hq⟩:Fin q)) rx (W0 q hq) q
  have H:=hp_map (hp_comp hinit hsearch) Zar
  convert H using 1
  · rfl
  · simp only [Zan]
    dsimp only [mY]
    ring
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma VV {q:ℕ} (x:Fin (2*q) → Bool) (v:Fin q → Bool):
    tL (Zbd x v)=true ↔ af v ≤ Nat.sqrt (af x):=by
  unfold tL
  rw [Jz,QY (by omega:q+q ≤ 2*q)]
  exact Nat.le_sqrt.symm
lemma Y5 (q:ℕ) (hq:0 < q):
    aj (fun z (_:Unit)=> @tL q z) (ta q):=by
  let F:=g9 (Fin (2*q)) q
  let i₀:F:=Zar ⟨0,hq⟩
  let G:Fin q → F:=Zar
  have hM:=Pe (r:=2*q) i₀ G G
  let j₀:Sum (Fin (2*q)) (Fin (2*q)):=Zaq ⟨0,by omega⟩
  have hLess:=hp_comp (xi (hp_wire Zaq) hM) (yQ j₀ Zaq Zar)
  have H:=hp_neg hLess
  convert H using 1 <;> first | rfl | dsimp only [ta];omega
lemma YX {q:ℕ} (x:Fin (2*q) → Bool):
    af (wa x)=Nat.sqrt (af x):=by
  unfold wa
  rw [OE]
  apply Du
  · intro v
    exact VV x v
  · apply Nat.sqrt_lt'.mpr
    have h:=cX x
    simpa only [Zbn 2,pow_mul] using h
lemma aal (q:ℕ) (hq:0 < q):
    aj (@wa q) (uj q):=by
  let i₀:Fin (2*q):=⟨0,by omega⟩
  have hzero:=x8 (fun _:(Fin (2*q) → Bool)=> fun _:Fin q=> false)
    (fun _=> hp_const i₀ false)
  have hinit:=xi (hp_wire (id:Fin (2*q) → Fin (2*q))) hzero
  have hsearch:=Ta (Zar (⟨0,hq⟩:Fin q)) tL (Y5 q hq) q
  have H:=hp_map (hp_comp hinit hsearch) Zar
  convert H using 1
  · rfl
  · simp only [Zan]
    dsimp only [uj]
    ring
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma DR {q:ℕ} (b:Fin q → Bool):
    af (pZ b)+af b+1=2^q:=by
  induction q with
  | zero=> rfl
  | succ q ih=>
    have h:=ih (fun i=> b i.castSucc)
    change af (fun i=> !(b i.castSucc))+af (fun i=> b i.castSucc)+1=2^q at h
    by_cases hb:b (Zal q)=true
    · simp [af,pZ,pow_succ,hb]
      omega
    · have hf:b (Zal q)=false:=by cases hv:b (Zal q) <;> simp_all
      simp [af,pZ,pow_succ,hf]
      omega
lemma KT {q:ℕ} (a b:Fin q → Bool):
    qz a b=true ↔ af b ≤ af a:=by
  have h:=PN a (pZ b) true
  have hc:=DR b
  have hlo:=cX (ri a b)
  change af (ri a b)+2^q*jD (qz a b)=_ at h
  simp only [jD,if_true] at h
  cases hs:qz a b
  · simp only [hs,Zbf,if_false,Zdz,ZbG] at h
    simp only [Zbf,false_iff]
    omega
  · simp only [hs,if_true,Nat.mul_one] at h
    constructor
    · intro _;omega
    · intro _;rfl
lemma DY {q:ℕ} (a b:Fin q → Bool):
    af (ri a b)=
      if af b ≤ af a then af a-af b
      else af a+2^q-af b:=by
  have h:=PN a (pZ b) true
  have hc:=DR b
  change af (ri a b)+2^q*jD (qz a b)=_ at h
  simp only [jD,if_true] at h
  by_cases hba:af b ≤ af a
  · have hs:=(KT a b).mpr hba
    rw [if_pos hba]
    simp [jD,hs] at h
    omega
  · have hs:qz a b=false:=by
      cases hs:qz a b
      · rfl
      · exact Zcb (hba ((KT a b).mp hs))
    rw [if_neg hba]
    simp [jD,hs] at h
    omega
lemma YL {ι:Type} {q:ℕ} (a:Fin q → ι):
    aj (fun x=> pZ (fun j=> x (a j))) q:=by
  convert x8 (fun x j=> !(x (a j))) (fun j=> hp_neg (hp_wire (fun _:Unit=> a j))) using 1
  · rfl
  · omega
lemma Zm {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aj (fun x=> ri (fun j=> x (a j)) (fun j=> x (b j))) (2*q^2+7*q+3):=by
  have H:=xk (hp_wire a) (YL b) (hp_const i₀ true)
  convert H using 1 <;> first | rfl | omega
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma QW {q:ℕ} (a b:Fin q → Bool):r6 (jY a b)=a:=by
  funext j
  simp only [r6,jY,dif_pos j.isLt]
lemma Aa {q:ℕ} (a b:Fin q → Bool):mq (jY a b)=b:=by
  funext j
  have hn:¬q+j.val < q:=by omega
  simp only [mq,jY,dif_neg hn,Nat.add_sub_cancel_left]
lemma wH {ι:Type} {f a b:(ι → Bool) → Unit → Bool} {sf sa sb:ℕ}
    (hf:aj f sf) (ha:aj a sa) (hb:aj b sb):
    aj (fun x (_:Unit)=> if f x () then a x () else b x ()) (sf+sa+sb+4):=by
  have H:=hp_comp (xi hf (xi ha hb))
    (Wl (Zaq ()) (Zar (Zaq ())) (Zar (Zar ())))
  convert H using 1 <;> first | rfl | omega
lemma NU {q:ℕ} (a b:Fin q → Bool):
    af (sX a b)=min (af a) (af b):=by
  by_cases h:kS a b=true
  · have hw:sX a b=a:=by funext j;exact if_pos h
    rw [hw,min_eq_left ((xb a b).mp h).le]
  · have hw:sX a b=b:=by funext j;exact if_neg h
    have hba:af b ≤ af a:=by
      have hn:¬af a < af b:=fun hh=> h ((xb a b).mpr hh)
      omega
    rw [hw,min_eq_right hba]
lemma YK {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aj (fun x=> sX (fun j=> x (a j)) (fun j=> x (b j))) (q*(11*q+7)):=by
  have hcmp:=yQ i₀ a b
  have H (j:Fin q):=wH hcmp (hp_wire (fun _:Unit=> a j))
    (hp_wire (fun _:Unit=> b j))
  convert x8 (fun x j=> sX (fun k=> x (a k)) (fun k=> x (b k)) j) H using 1 <;> ring
lemma WordOp.xj {q:ℕ} (op:WordOp) (a b:Fin q → Bool)
    (hv:op.valid (af a) (af b)):
    af (op.wordValue a b)=op.natValue (af a) (af b) % 2^q:=by
  cases op with
  | constant n=> exact Bc q n
  | add=> simpa only [WordOp.wordValue,WordOp.natValue,jD,Zbf,if_false,ZbG] using FZ a b false
  | multiply=> exact QX q a b
  | subtract=>
    change af b ≤ af a at hv
    change af (ri a b)=(af a-af b) % 2^q
    rw [DY,if_pos hv,Zbj ((ZcC _ _).trans_lt (cX a))]
  | divide=>
    have hd:0 < af (mq (jY a b)):=by rw [Aa];exact hv
    change af (r0 (jY a b))=(af a/af b) % 2^q
    rw [Q7 _ hd,QW,Aa,
      Zbj ((ZcN _ _).trans_lt (cX a))]
  | squareRoot=>
    change af (wa (nk (2*q) a))=Nat.sqrt (af a) % 2^q
    rw [YX,padWord_value (2*q) (by omega),
      Zbj ((Nat.sqrt_le_self _).trans_lt (cX a))]
  | minimum=>
    change af (sX a b)=min (af a) (af b) % 2^q
    rw [NU,Zbj ((min_le_left _ _).trans_lt (cX a))]
lemma Mx {ι:Type} (i₀:ι) {q:ℕ} (hq:0 < q) (op:WordOp) (a b:Fin q → ι):
    aj (fun x=> op.wordValue (fun j=> x (a j)) (fun j=> x (b j))) (op.cost q):=by
  cases op with
  | constant n=>
    have H:=x8 (fun _:ι → Bool=> fun j:Fin q=> Zay n j.val)
      (fun j=> hp_const i₀ _)
    convert H using 1 <;> first | rfl | dsimp only [WordOp.cost];omega
  | add=>
    have H:=xk (hp_wire a) (hp_wire b) (hp_const i₀ false)
    convert H using 1 <;> first | rfl | dsimp only [WordOp.cost];omega
  | multiply=> exact Pe i₀ a b
  | subtract=> exact Zm i₀ a b
  | divide=>
    have H:=hp_comp (hp_wire (jY a b)) (ZX q hq)
    convert H using 1
    · funext x
      change r0 (jY (fun j=> x (a j)) (fun j=> x (b j)))=r0 (x ∘ jY a b)
      congr 1
      funext j
      simp only [jY,Zbe]
      split_ifs <;> rfl
    · simp only [WordOp.cost,ZbC]
  | squareRoot=>
    have H:=hp_comp (hp_padWord (r:=2*q) i₀ a) (aal q hq)
    convert H using 1 <;> first | rfl | dsimp only [WordOp.cost];omega
  | minimum=> exact YK i₀ a b
lemma WordOp.x6 (q:ℕ) (op:WordOp):op.cost q ≤ eZ q:=by
  cases op <;> dsimp only [WordOp.cost,eZ] <;> omega
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma ArithmeticInstruction.VB {R q:ℕ} (I:ArithmeticInstruction R)
    (x:(Fin R×Fin q) → Bool) (hx:I.Safe q (dC x)):
    dC (I.wordStep x)=I.natStep (dC x):=by
  funext i
  by_cases hi:i=I.destination
  · subst i
    have hw:(fun j=> I.wordStep x (I.destination,j))=
        I.operation.wordValue (fun j=> x (I.first,j)) (fun j=> x (I.second,j)):=by
      funext j
      exact if_pos rfl
    change af (fun j=> I.wordStep x (I.destination,j))=_
    rw [hw,WordOp.xj _ _ _ hx.1]
    change I.operation.natValue (dC x I.first) (dC x I.second) % 2^q=_
    rw [Zbj hx.2]
    exact (ZaK I.destination
      (I.operation.natValue (dC x I.first) (dC x I.second)) (dC x)).symm
  · have hw:(fun j=> I.wordStep x (i,j))=(fun j=> x (i,j)):=by
      funext j
      exact if_neg hi
    change af (fun j=> I.wordStep x (i,j))=_
    rw [hw]
    change dC x i=Zag (dC x) I.destination _ i
    exact (Zax hi _ _).symm
lemma Ax {R q:ℕ} (ops:List (ArithmeticInstruction R))
    (x:(Fin R×Fin q) → Bool) (hs:ArithmeticSafe q ops (dC x)):
    dC (tE ops x)=bS ops (dC x):=by
  induction ops generalizing x with
  | nil=> rfl
  | cons I ops ih=>
    change dC (tE ops (I.wordStep x))=
      bS ops (I.natStep (dC x))
    rw [← I.VB x hs.1]
    apply ih
    rw [I.VB x hs.1]
    exact hs.2
lemma Tj {R q:ℕ} (i₀:Fin R×Fin q) (hq:0 < q)
    (I:ArithmeticInstruction R):
    aj (@ArithmeticInstruction.wordStep R q I) (R*q*eZ q):=by
  have H (p:Fin R×Fin q):aj (fun x (_:Unit)=> I.wordStep x p) (eZ q):=by
    by_cases hp:p.1=I.destination
    · have h:=hp_map (Mx i₀ hq I.operation (fun j=> (I.first,j)) (fun j=> (I.second,j)))
        (fun _:Unit=> p.2)
      have h':=hp_mono h (I.operation.x6 q)
      convert h' using 1
      funext x u
      exact if_pos hp
    · have h:=hp_mono (hp_wire (fun _:Unit=> p)) (ZaE (eZ q))
      convert h using 1
      funext x u
      exact if_neg hp
  have h:=wF I.wordStep H
  simpa only [ZaL,Zan] using h
lemma Eg {R q:ℕ} (i₀:Fin R×Fin q) (hq:0 < q)
    (ops:List (ArithmeticInstruction R)):
    aj (@tE R q ops) (ops.length*(R*q*eZ q)):=by
  induction ops with
  | nil=>
    convert hp_wire (id:(Fin R×Fin q) → (Fin R×Fin q)) using 1 <;> first | rfl | simp
  | cons I ops ih=>
    have H:=hp_comp (Tj i₀ hq I) ih
    convert H using 1 <;> first | rfl | simp only [ZaD];ring
lemma Nj (q:ℕ):eZ q ≤ 1000*(q+1)^4:=by
  dsimp only [eZ,mY,oJ,uj,ta]
  ring_nf
  omega
end BooleanPrograms
end
section
namespace BooleanPrograms
lemma St (op:WordOp) (q a b:ℕ) (hq:0 < q)
    (hc:op.ConstantBound q) (ha:a < 2^q) (hb:b < 2^q):
    op.natValue a b < 2^(2*q):=by
  have he:2^(2*q)=(2^q)^2:=by rw [Zbn 2,pow_mul]
  have hp:2 ≤ 2^q:=by simpa using (Zbo (by decide:1 ≤ 2) hq)
  rw [he]
  cases op with
  | constant n=> exact hc.trans_le (by nlinarith)
  | add=> change a+b < (2^q)^2;nlinarith
  | multiply=> change a*b < (2^q)^2;nlinarith
  | subtract=> exact (ZcC a b).trans_lt (ha.trans_le (by nlinarith))
  | divide=> exact (ZcN a b).trans_lt (ha.trans_le (by nlinarith))
  | squareRoot=> exact (Nat.sqrt_le_self a).trans_lt (ha.trans_le (by nlinarith))
  | minimum=> exact (min_le_left a b).trans_lt (ha.trans_le (by nlinarith))
lemma ArithmeticSafe.mono {R:ℕ} {q Q:ℕ} (h:q ≤ Q)
    (ops:List (ArithmeticInstruction R)) (x:Fin R → ℕ)
    (hs:ArithmeticSafe q ops x):ArithmeticSafe Q ops x:=by
  induction ops generalizing x with
  | nil=> trivial
  | cons I ops ih=>
    exact ⟨⟨hs.1.1,hs.1.2.trans_le (Zbo (by decide) h)⟩,ih _ hs.2⟩
lemma UB {R:ℕ} (ops:List (ArithmeticInstruction R))
    (q:ℕ) (hq:0 < q) (x:Fin R → ℕ) (hx:∀ i,x i < 2^q)
    (hc:∀ I ∈ ops,I.operation.ConstantBound q) (hv:uz ops x):
    ArithmeticSafe (q*2^ops.length) ops x:=by
  induction ops generalizing q x with
  | nil=> trivial
  | cons I ops ih=>
    have hstep:=St I.operation q (x I.first) (x I.second)
      hq (hc I (by simp)) (hx _) (hx _)
    have hx':∀ i,I.natStep x i < 2^(2*q):=by
      intro i
      by_cases hi:i=I.destination
      · subst i;simpa [ArithmeticInstruction.natStep] using hstep
      · rw [ArithmeticInstruction.natStep,Zax hi]
        exact (hx i).trans_le (Zbo (by decide) (by omega))
    have hc':∀ J ∈ ops,J.operation.ConstantBound (2*q):=by
      intro J hJ
      have hj:=hc J (by simp [hJ])
      cases ho:J.operation <;> simp only [ho,WordOp.ConstantBound] at *
      exact hj.trans_le (Zbo (by decide) (by omega))
    have ht:=ih (2*q) (by omega) (I.natStep x) hx' hc' hv.2
    have yJ:q*2^(I::ops).length=(2*q)*2^ops.length:=by
      simp only [ZaD,pow_succ];ring
    rw [yJ]
    refine ⟨⟨hv.1,?_⟩,ht⟩
    exact hstep.trans_le (Zbo (by decide)
      (Nat.le_mul_of_pos_right _ (by positivity)))
end BooleanPrograms
end
section
lemma Rz (p q b:ℕ) (hq:0 < q):
    q*(iN p q b)^2 ≤ p*2^(2*b) ∧
      p*2^(2*b) < q*(iN p q b+1)^2:=by
  let N:=p*2^(2*b)
  let D:=N/q
  let F:=Nat.sqrt D
  have hrem:=Zdy N hq
  have aaR:N%q+q*D=N:=Zes N q
  have abW:F^2 ≤ D:=Nat.sqrt_le' D
  have aaC:D < (F+1)^2:=by simpa only [pow_two] using Nat.lt_succ_sqrt D
  change q*F^2 ≤ N ∧ N < q*(F+1)^2
  constructor
  · exact (ZbD q abW).trans (by omega)
  · have hN:N < q*(D+1):=by nlinarith
    exact hN.trans_le (ZbD q (Zbk aaC))
lemma La (p q b:ℕ) (hq:0 < q):
    (iN p q b:ℝ)/(2:ℝ)^b ≤ Zac ((p:ℝ)/(q:ℝ)) ∧
      Zac ((p:ℝ)/(q:ℝ)) < ((iN p q b:ℝ)+1)/(2:ℝ)^b:=by
  let F:=iN p q b
  let S:ℝ:=(2:ℝ)^b
  let R:ℝ:=(p:ℝ)/(q:ℝ)
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hS:0 < S:=by dsimp only [S];positivity
  have hR:0 ≤ R:=div_nonneg (ZbU _) hqR.le
  obtain ⟨hl,hu⟩:=Rz p q b hq
  have abW:(q:ℝ)*(F:ℝ)^2 ≤ (p:ℝ)*(2:ℝ)^(2*b):=by exact_mod_cast hl
  have aaC:(p:ℝ)*(2:ℝ)^(2*b) < (q:ℝ)*((F:ℝ)+1)^2:=by exact_mod_cast hu
  have ad7:(2:ℝ)^(2*b)=S^2:=by dsimp only [S];rw [Zbn 2,pow_mul]
  rw [ad7] at abW aaC
  have ac_:(F:ℝ)^2 ≤ R*S^2:=by
    dsimp only [R]
    rw [div_mul_eq_mul_div,le_div_iff₀ hqR]
    nlinarith only [abW]
  have acj:R*S^2 < ((F:ℝ)+1)^2:=by
    dsimp only [R]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hqR]
    nlinarith only [aaC]
  have hsq:(Zac R*S)^2=R*S^2:=by rw [mul_pow,ZbS hR]
  have hy:0 ≤ Zac R*S:=mul_nonneg (ZbE _) hS.le
  have hF:(0:ℝ) ≤ F:=ZbU _
  constructor
  · apply (div_le_iff₀ hS).mpr
    nlinarith only [ac_,hsq,hy,hF]
  · apply (lt_div_iff₀ hS).mpr
    nlinarith only [acj,hsq,hy,hF]
lemma A8 (p q b:ℕ) (hq:0 < q):
    0 ≤ Zac ((p:ℝ)/(q:ℝ))-(iN p q b:ℝ)/(2:ℝ)^b ∧
      Zac ((p:ℝ)/(q:ℝ))-(iN p q b:ℝ)/(2:ℝ)^b < ((2:ℝ)^b)⁻¹:=by
  obtain ⟨hl,hu⟩:=La p q b hq
  rw [add_div] at hu
  simp only [one_div] at hu
  exact ⟨sub_nonneg.mpr hl,by linarith⟩
end
section
open scoped BigOperators
lemma Vz (m:ℕ) (x:ℝ) (hx:0 ≤ x) (hx':x ≤ 1/2):
    |arctanPolynomial m x-ZaW x| ≤ (1/4:ℝ)^m:=by
  have ZF (j:ℕ):‖(-1:ℝ)^j*x^(2*j+1)/((2*j+1:ℕ):ℝ)‖ ≤ (1/2:ℝ)*(1/4:ℝ)^j:=by
    have hd:(1:ℝ) ≤ ((2*j+1:ℕ):ℝ):=by exact_mod_cast (by omega:1 ≤ 2*j+1)
    calc
      _=x^(2*j+1)/((2*j+1:ℕ):ℝ):=by
        rw [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
          ZcD,abs_of_nonneg (pow_nonneg hx _),ZcD,
          abs_of_nonneg (ZbU (2*j+1))]
      _ ≤ x^(2*j+1):=div_le_self (pow_nonneg hx _) hd
      _ ≤ (1/2:ℝ)^(2*j+1):=by gcongr
      _=(1/2:ℝ)*(1/4:ℝ)^j:=by
        rw [pow_add,pow_one,pow_mul]
        norm_num
        ring
  have hsum:=Real.hasSum_arctan (show ‖x‖ < 1 from by rw [ZcD,abs_of_nonneg hx];linarith)
  have h:=norm_sub_le_of_geometric_bound_of_hasSum (by norm_num:(1/4:ℝ) < 1) ZF hsum m
  have hp:(0:ℝ) ≤ (1/4:ℝ)^m:=by positivity
  change |arctanPolynomial m x-ZaW x| ≤ _ at h
  have hc:(1/2:ℝ)*(1/4:ℝ)^m/(1-1/4) ≤ (1/4:ℝ)^m:=by
    norm_num
    nlinarith only [hp]
  exact h.trans hc
lemma Zb (x y:ℝ):|ZaW y-ZaW x| ≤ |y-x|:=by
  have aaQ:∀ z ∈ (Set.univ:Set ℝ),DifferentiableAt ℝ ZaW z:=
    fun z _=> Real.differentiableAt_arctan z
  have hbound:∀ z ∈ (Set.univ:Set ℝ),‖deriv ZaW z‖ ≤ (1:ℝ):=by
    intro z hz
    rw [Real.deriv_arctan]
    simp only [ZcD,abs_of_nonneg (by positivity:(0:ℝ) ≤ 1/(1+z^2))]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg z]) (by positivity)
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le aaQ hbound convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa only [ZcD,one_mul] using h
lemma E5 (t:ℝ) (ht:0 ≤ t) (ht':t ≤ 1):
    0 ≤ halfAngleParameter t ∧ halfAngleParameter t ≤ 1/2:=by
  have hs:=ZbE (1+t^2)
  have hsq:=ZbS (by positivity:(0:ℝ) ≤ 1+t^2)
  have hst:t ≤ Zac (1+t^2):=by nlinarith
  constructor
  · exact div_nonneg ht (by linarith)
  · apply (div_le_iff₀ (by linarith:(0:ℝ) < 1+Zac (1+t^2))).mpr
    nlinarith
lemma RV (t:ℝ) (ht:0 ≤ t) (ht':t ≤ 1):
    2*ZaW (halfAngleParameter t)=ZaW t:=by
  let u:=halfAngleParameter t
  let D:=1+Zac (1+t^2)
  have hD:0 < D:=by dsimp only [D];positivity
  obtain ⟨hu,hu'⟩:=E5 t ht ht'
  have hgap:0 < 1-u^2:=by dsimp only [u];nlinarith
  have hsq:=ZbS (by positivity:(0:ℝ) ≤ 1+t^2)
  have huD:u*D=t:=by
    dsimp only [u,halfAngleParameter,D]
    exact div_mul_cancel₀ _ (ne_of_gt hD)
  have adM:u^2*D=Zac (1+t^2)-1:=by
    dsimp only [u,halfAngleParameter,D]
    field_simp
    nlinarith only [hsq]
  have hgD:(1-u^2)*D=2:=by dsimp only [D] at *;nlinarith only [adM]
  have hquot:2*u/(1-u^2)=t:=by
    apply (div_eq_iff (ne_of_gt hgap)).mpr
    apply mul_right_cancel₀ (ne_of_gt hD)
    calc
      2*u*D=2*t:=by rw [mul_assoc,huD]
      _=t*(1-u^2)*D:=by rw [mul_assoc,hgD];ring
  have h:=Real.two_mul_arctan (x:=u) (by dsimp only [u];linarith) (by dsimp only [u];linarith)
  rw [hquot] at h
  exact h
end
section
lemma V3 (p q b:ℕ) (hq:0 < q):
    q*mR p q b ≤ p*2^b ∧ p*2^b < q*(mR p q b+1):=by
  let N:=p*2^b
  let F:=N/q
  have he:N%q+q*F=N:=Zes N q
  have hr:=Zdy N hq
  change q*F ≤ N ∧ N < q*(F+1)
  constructor
  · omega
  · nlinarith
lemma Qe (p q b:ℕ) (hq:0 < q):
    (mR p q b:ℝ)/(2:ℝ)^b ≤ (p:ℝ)/(q:ℝ) ∧
      (p:ℝ)/(q:ℝ) < ((mR p q b:ℝ)+1)/(2:ℝ)^b:=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hS:(0:ℝ) < (2:ℝ)^b:=by positivity
  obtain ⟨hl,hu⟩:=V3 p q b hq
  have hlR:(q:ℝ)*(mR p q b:ℝ) ≤ (p:ℝ)*(2:ℝ)^b:=by exact_mod_cast hl
  have huR:(p:ℝ)*(2:ℝ)^b < (q:ℝ)*((mR p q b:ℝ)+1):=by exact_mod_cast hu
  constructor
  · apply (div_le_div_iff₀ hS hqR).mpr
    nlinarith only [hlR]
  · apply (div_lt_div_iff₀ hqR hS).mpr
    nlinarith only [huR]
lemma OY (p q b:ℕ) (hq:0 < q):
    0 ≤ (p:ℝ)/(q:ℝ)-(mR p q b:ℝ)/(2:ℝ)^b ∧
      (p:ℝ)/(q:ℝ)-(mR p q b:ℝ)/(2:ℝ)^b < ((2:ℝ)^b)⁻¹:=by
  obtain ⟨hl,hu⟩:=Qe p q b hq
  rw [add_div] at hu
  simp only [one_div] at hu
  exact ⟨sub_nonneg.mpr hl,by linarith⟩
lemma yC (a a' b b':ℝ)
    (ha':0 ≤ a') (aeh:a' ≤ 1) (hb:0 ≤ b) (hb':0 ≤ b'):
    |a/(1+b)-a'/(1+b')| ≤ |a-a'|+|b-b'|:=by
  have hB:1 ≤ 1+b:=by linarith
  have hB':1 ≤ 1+b':=by linarith
  have hprod:1 ≤ (1+b)*(1+b'):=by nlinarith
  have he:a/(1+b)-a'/(1+b')=(a-a')/(1+b)+a'*(b'-b)/((1+b)*(1+b')):=by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |(a-a')/(1+b)|+|a'*(b'-b)/((1+b)*(1+b'))|:=abs_add_le _ _
    _=|a-a'|/(1+b)+a'*|b-b'|/((1+b)*(1+b')):=by
      rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by linarith:0 ≤ 1+b),
        abs_of_nonneg (by nlinarith:0 ≤ (1+b)*(1+b')),abs_of_nonneg ha',abs_sub_comm b' b]
    _ ≤ |a-a'|+|b-b'|:=by
      apply add_le_add (div_le_self (abs_nonneg _) hB)
      apply (div_le_self (mul_nonneg ha' (abs_nonneg _)) hprod).trans
      exact mul_le_of_le_one_left (abs_nonneg _) aeh
end
section
lemma IH (x y:ℝ) (hx:0 ≤ x) (hy:0 ≤ y):
    |Zac (1+x^2)-Zac (1+y^2)| ≤ |x-y|:=by
  have H (a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) (hab:a ≤ b):
      Zac (1+b^2)-Zac (1+a^2) ≤ b-a:=by
    let A:=Zac (1+a^2)
    let B:=Zac (1+b^2)
    have hA:0 ≤ A:=ZbE _
    have hB:0 ≤ B:=ZbE _
    have ael:A^2=1+a^2:=ZbS (by positivity)
    have aek:B^2=1+b^2:=ZbS (by positivity)
    have hAa:a ≤ A:=by nlinarith
    have hBb:b ≤ B:=by nlinarith
    have hA1:1 ≤ A:=by nlinarith
    change B-A ≤ b-a
    by_contra h
    have hp:0 < ((B-A)-(b-a))*(B+A):=mul_pos (by linarith) (by linarith)
    have hq:0 ≤ (b-a)*((B+A)-(b+a)):=mul_nonneg (sub_nonneg.mpr hab) (by linarith)
    nlinarith only [hp,hq,ael,aek]
  rcases le_total x y with hxy|hyx
  · have hs:Zac (1+x^2) ≤ Zac (1+y^2):=Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h:=H x y hx hy hxy
    linarith
  · have hs:Zac (1+y^2) ≤ Zac (1+x^2):=Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hs),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact H y x hy hx hyx
lemma N4 (x y:ℝ) (hx:0 ≤ x) (hx':x ≤ 1)
    (hy:0 ≤ y) (hy':y ≤ 1):
    |halfAngleParameter x-halfAngleParameter y| ≤ 2*|x-y|:=by
  have h:=yC x y (Zac (1+x^2)) (Zac (1+y^2))
    hy hy' (ZbE _) (ZbE _)
  apply h.trans
  have hs:=IH x y hx hy
  linarith
lemma YB (u v:ℝ) (hv:v ≤ 1/2):
    |min u (1/2)-v| ≤ |u-v|:=by
  by_cases hu:u ≤ 1/2
  · rw [min_eq_left hu]
  · have hvu:v ≤ u:=by linarith
    rw [min_eq_right (by linarith),abs_of_nonneg (by linarith:0 ≤ (1/2:ℝ)-v),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith
lemma Ls (c s cf sf t₀ h₀ u₀ δ:ℝ)
    (hc:0 ≤ c) (hs:0 ≤ s) (hs1:s ≤ 1)
    (hcf:0 ≤ cf) (hsf:0 ≤ sf) (adz:sf ≤ 1)
    (ht:0 ≤ t₀) (ht1:t₀ ≤ 1) (hh:0 ≤ h₀) (hu:0 ≤ u₀)
    (hδ:0 ≤ δ) (hec:|cf-c| ≤ δ) (hes:|sf-s| ≤ δ)
    (het:|t₀-sf/(1+cf)| ≤ δ) (heh:|h₀-Zac (1+t₀^2)| ≤ δ)
    (heu:|u₀-t₀/(1+h₀)| ≤ δ):
    0 ≤ min u₀ (1/2) ∧ min u₀ (1/2) ≤ 1/2 ∧
      |min u₀ (1/2)-halfAngleParameter (s/(1+c))| ≤ 8*δ:=by
  let t:=s/(1+c)
  have ht0:0 ≤ t:=div_nonneg hs (by linarith)
  have ht2:t ≤ 1:=by
    apply (div_le_iff₀ (by linarith:(0:ℝ) < 1+c)).mpr
    linarith
  have abb:|sf/(1+cf)-t| ≤ 2*δ:=by
    have h:=yC sf s cf c hs hs1 hcf hc
    dsimp only [t]
    linarith
  have acP:|t₀-t| ≤ 3*δ:=by
    have h:=abs_sub_le t₀ (sf/(1+cf)) t
    linarith
  have ado:|t₀/(1+h₀)-halfAngleParameter t₀| ≤ δ:=by
    have h:=yC t₀ t₀ h₀ (Zac (1+t₀^2))
      ht ht1 hh (ZbE _)
    simp only [sub_self,abs_zero,zero_add] at h
    exact h.trans heh
  have acN:|u₀-halfAngleParameter t₀| ≤ 2*δ:=by
    have h:=abs_sub_le u₀ (t₀/(1+h₀)) (halfAngleParameter t₀)
    linarith
  have hclamp:=YB u₀ (halfAngleParameter t₀) (E5 t₀ ht ht1).2
  have hhalf:=N4 t₀ t ht ht1 ht0 ht2
  refine ⟨le_min hu (by norm_num),min_le_right _ _,?_⟩
  have h:=abs_sub_le (min u₀ (1/2)) (halfAngleParameter t₀) (halfAngleParameter t)
  change |min u₀ (1/2)-halfAngleParameter t| ≤ 8*δ
  linarith
end
section
lemma xJ (b N:ℕ):0 ≤ dyadicValue b N:=by unfold dyadicValue;positivity
lemma B3 (b N D:ℕ):
    dyadicValue b N/(1+dyadicValue b D)=(N:ℝ)/((2^b+D:ℕ):ℝ):=by
  unfold dyadicValue
  push_cast
  field_simp
lemma Vj (T b:ℕ):
    0 ≤ Zac (1+(dyadicValue b T)^2)-dyadicValue b (ll T b) ∧
      Zac (1+(dyadicValue b T)^2)-dyadicValue b (ll T b) < ((2:ℝ)^b)⁻¹:=by
  let N:=(2^b)^2+T^2
  have hpow:2^(2*b)=(2^b)^2:=by rw [Zbn 2,pow_mul]
  have hF:iN N ((2^b)^2) b=ll T b:=by
    rw [iN,hpow,Nat.mul_div_cancel N (by positivity)]
    rfl
  have hR:(N:ℝ)/(((2^b)^2:ℕ):ℝ)=1+(dyadicValue b T)^2:=by
    dsimp only [N,dyadicValue]
    push_cast
    field_simp
  have h:=A8 N ((2^b)^2) b (by positivity)
  rw [hF,hR] at h
  exact h
lemma YN (b:ℕ) (hb:0 < b):dyadicValue b (2^b/2)=1/2:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (ZdO hb)
  unfold dyadicValue
  rw [pow_succ,Nat.mul_div_cancel _ (by decide:0 < 2)]
  push_cast
  field_simp
  rw [pow_succ]
lemma T3 (p q b:ℕ) (hb:0 < b):
    dyadicValue b (c4 p q b)=min (dyadicValue b (pN p q b)) (1/2):=by
  unfold c4 dyadicValue
  rw [Nat.cast_min,← min_div_div_right (by positivity:(0:ℝ) ≤ (2:ℝ)^b)]
  exact congrArg (min ((pN p q b:ℝ)/(2:ℝ)^b)) (YN b hb)
lemma J8 (p q b:ℕ) (hq:0 < q) (hpq:p ≤ q) (hb:0 < b):
    0 ≤ dyadicValue b (c4 p q b) ∧
      dyadicValue b (c4 p q b) ≤ 1/2 ∧
      |dyadicValue b (c4 p q b)-
        halfAngleParameter (Zac (((q-p:ℕ):ℝ)/(q:ℝ))/(1+Zac ((p:ℝ)/(q:ℝ))))| ≤
        8*((2:ℝ)^b)⁻¹:=by
  let c:=Zac ((p:ℝ)/(q:ℝ))
  let s:=Zac (((q-p:ℕ):ℝ)/(q:ℝ))
  let cf:=dyadicValue b (tW p q b)
  let sf:=dyadicValue b (tV p q b)
  let t₀:=dyadicValue b (lW p q b)
  let h₀:=dyadicValue b (ll (lW p q b) b)
  let u₀:=dyadicValue b (pN p q b)
  let δ:=((2:ℝ)^b)⁻¹
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hc:0 ≤ c:=ZbE _
  have hs:0 ≤ s:=ZbE _
  have hc1:c ≤ 1:=Real.sqrt_le_one.mpr ((div_le_one hqR).mpr (by exact_mod_cast hpq))
  have hs1:s ≤ 1:=Real.sqrt_le_one.mpr ((div_le_one hqR).mpr (by exact_mod_cast ZcC q p))
  have hcf:0 ≤ cf:=xJ _ _
  have hsf:0 ≤ sf:=xJ _ _
  have hec:=A8 p q b hq
  have hes:=A8 (q-p) q b hq
  change 0 ≤ c-cf ∧ c-cf < δ at hec
  change 0 ≤ s-sf ∧ s-sf < δ at hes
  have adz:sf ≤ 1:=by linarith [hes.1]
  have hec':|cf-c| ≤ δ:=by rw [abs_of_nonpos (by linarith [hec.1])];linarith [hec.2]
  have aea:|sf-s| ≤ δ:=by rw [abs_of_nonpos (by linarith [hes.1])];linarith [hes.2]
  have het:=OY (tV p q b) (2^b+tW p q b) b (by positivity)
  rw [← B3] at het
  change 0 ≤ sf/(1+cf)-t₀ ∧ sf/(1+cf)-t₀ < δ at het
  have ht:0 ≤ t₀:=xJ _ _
  have ht1:t₀ ≤ 1:=by
    have hr:sf/(1+cf) ≤ 1:=(div_le_one (by linarith)).mpr (by linarith)
    linarith [het.1]
  have ad_:|t₀-sf/(1+cf)| ≤ δ:=by rw [abs_of_nonpos (by linarith [het.1])];linarith [het.2]
  have heh:=Vj (lW p q b) b
  change 0 ≤ Zac (1+t₀^2)-h₀ ∧ Zac (1+t₀^2)-h₀ < δ at heh
  have aeb:|h₀-Zac (1+t₀^2)| ≤ δ:=by rw [abs_of_nonpos (by linarith [heh.1])];linarith [heh.2]
  have heu:=OY (lW p q b)
    (2^b+ll (lW p q b) b) b (by positivity)
  rw [← B3] at heu
  change 0 ≤ t₀/(1+h₀)-u₀ ∧ t₀/(1+h₀)-u₀ < δ at heu
  have ad9:|u₀-t₀/(1+h₀)| ≤ δ:=by rw [abs_of_nonpos (by linarith [heu.1])];linarith [heu.2]
  have h:=Ls c s cf sf t₀ h₀ u₀ δ hc hs hs1 hcf hsf adz
    ht ht1 (xJ _ _) (xJ _ _) (by dsimp only [δ];positivity)
    hec' aea ad_ aeb ad9
  rw [T3 p q b hb]
  exact h
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
lemma ER (p q b:ℕ):
    nD p q b 22=c4 p q b:=by
  have he:2^(2*b)=(2^b)^2:=by rw [Zbn 2,pow_mul]
  unfold c4 pN lW tW
    tV ll mR iN
  rw [he]
  simp only [pow_two]
  rfl
lemma K5 (p q b:ℕ) (hq:0 < q) (hpq:p ≤ q):
    uz (es b) (dm p q):=by
  norm_num [es,dm,i_,uz,
    ArithmeticInstruction.natStep,WordOp.valid,WordOp.natValue,Zag,hq,hpq]
  simp [hq,hpq,pow_ne_zero]
lemma GA (b u:ℕ) (hb:b < u) (hu:1 < u):
    ∀ I ∈ es b,I.operation.ConstantBound u:=by
  simp [es,i_,WordOp.ConstantBound]
  exact ⟨Zcr (by decide) hb,
    by simpa using Zcr (by decide:1 < 2) hu⟩
lemma Mg (p q b A:ℕ) (hq:0 < q) (hpq:p ≤ q)
    (hqA:q < 2^A):
    ArithmeticSafe ((A+b+2)*2^21) (es b)
      (dm p q):=by
  have hi:∀ i,dm p q i < 2^(A+b+2):=by
    intro i
    have hpow:2^A ≤ 2^(A+b+2):=Zbo (by decide) (by omega)
    unfold dm
    split_ifs
    · exact (hpq.trans_lt hqA).trans_le hpow
    · exact hqA.trans_le hpow
    · positivity
  have h:=UB (es b) (A+b+2) (by omega)
    (dm p q) hi
    (GA b (A+b+2) (by omega) (by omega))
    (K5 p q b hq hpq)
  exact h
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma SO {q:ℕ} (p d:Fin q → Bool):
    dC (pw p d)=dm (af p) (af d):=by
  funext i
  unfold dm dC pw
  by_cases hi:i=0
  · simp only [hi,ite_true]
  · by_cases hj:i=1
    · simp [hj]
    · simp only [hi,hj,ite_false]
      exact xu q
end
section
lemma Zc (x:ℝ) (j m:ℕ):
    kU x j m=∑ i ∈ Finset.range m,(-1:ℝ)^i*x^(2*i)/((2*(j+i)+1:ℕ):ℝ):=by
  induction m generalizing j with
  | zero=> simp [kU]
  | succ m ih=>
    rw [kU,ih,Finset.sum_range_succ']
    simp only [Zdz,pow_zero,mul_one,one_mul,zero_add,ZbG]
    rw [sub_eq_add_neg]
    conv_rhs=> rw [add_comm]
    congr 1
    rw [ZaM,← ZfM]
    apply Zaj rfl
    intro i hi
    have he:2*(i+1)=2*i+2:=by omega
    have hd:j+1+i=j+(i+1):=by omega
    rw [hd,pow_succ,he,pow_add]
    ring
lemma UC (x:ℝ) (m:ℕ):
    arctanPolynomial m x=x*kU x 0 m:=by
  rw [Zc,ZaM]
  unfold arctanPolynomial
  apply Zaj rfl
  intro i hi
  simp only [ZbC,pow_add,pow_one]
  ring
lemma Au (U b j m:ℕ) (hU:U ≤ 2^b):
    cN U b j m ≤ 2^b/(2*j+1):=by
  cases m with
  | zero=> simp [cN]
  | succ m=> exact ZcC _ _
lemma Oc (U b j m:ℕ) (hU:U ≤ 2^b):
    U^2*cN U b (j+1) m/(2^b)^2 ≤ 2^b/(2*j+1):=by
  have hp:0 < (2^b)^2:=by positivity
  have hUU:U^2 ≤ (2^b)^2:=by gcongr
  calc
    _ ≤ (2^b)^2*cN U b (j+1) m/(2^b)^2:=by gcongr
    _=cN U b (j+1) m:=Nat.mul_div_cancel_left _ hp
    _ ≤ 2^b/(2*(j+1)+1):=Au U b (j+1) m hU
    _ ≤ 2^b/(2*j+1):=Nat.div_le_div_left (by omega) (by omega)
lemma yD (N D b:ℕ) (hD:0 < D):
    |dyadicValue b (N/D)-(N:ℝ)/((D:ℝ)*(2:ℝ)^b)| < ((2:ℝ)^b)⁻¹:=by
  have hS:(0:ℝ) < (2:ℝ)^b:=by positivity
  have hDR:(0:ℝ) < D:=by exact_mod_cast hD
  have abW:D*(N/D) ≤ N:=Nat.mul_div_le N D
  have aaC:N < D*(N/D+1):=by
    have:=Zdy N hD
    have:=Zes N D
    nlinarith
  have hlR:(D:ℝ)*(N/D:ℕ) ≤ (N:ℝ):=by exact_mod_cast abW
  have hhR:(N:ℝ) < (D:ℝ)*((N/D:ℕ)+1):=by exact_mod_cast aaC
  have hl:(N/D:ℕ)/(2:ℝ)^b ≤ (N:ℝ)/((D:ℝ)*(2:ℝ)^b):=by
    apply (div_le_div_iff₀ hS (mul_pos hDR hS)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlR hS.le]
  have hh:(N:ℝ)/((D:ℝ)*(2:ℝ)^b) < ((N/D:ℕ)+1)/(2:ℝ)^b:=by
    apply (div_lt_div_iff₀ (mul_pos hDR hS) hS).mpr
    nlinarith only [mul_lt_mul_of_pos_right hhR hS]
  change |(N/D:ℕ)/(2:ℝ)^b-(N:ℝ)/((D:ℝ)*(2:ℝ)^b)| < _
  rw [abs_of_nonpos (sub_nonpos.mpr hl),add_div] at *
  simp only [one_div] at *
  linarith
lemma MM (U b j m:ℕ) (hU:U ≤ 2^b):
    |dyadicValue b (cN U b j (m+1))-
      (1/((2*j+1:ℕ):ℝ)-(dyadicValue b U)^2*
        dyadicValue b (cN U b (j+1) m))| ≤ 2*((2:ℝ)^b)⁻¹:=by
  let A:=cN U b (j+1) m
  have hbase:=yD (2^b) (2*j+1) b (by omega)
  have adJ:|dyadicValue b (2^b/(2*j+1))-1/((2*j+1:ℕ):ℝ)| < ((2:ℝ)^b)⁻¹:=by
    convert hbase using 2
    push_cast
    field_simp
  have hprod:=yD (U^2*A) ((2^b)^2) b (by positivity)
  have adB:|dyadicValue b (U^2*A/(2^b)^2)-
      (dyadicValue b U)^2*dyadicValue b A| < ((2:ℝ)^b)⁻¹:=by
    convert hprod using 2
    unfold dyadicValue
    push_cast
    field_simp
  have hs:=Oc U b j m hU
  have he:dyadicValue b (cN U b j (m+1))=
      dyadicValue b (2^b/(2*j+1))-dyadicValue b (U^2*A/(2^b)^2):=by
    unfold cN dyadicValue
    rw [ZcO hs,sub_div]
  rw [he]
  have ht:=abs_sub_le (dyadicValue b (2^b/(2*j+1))-1/((2*j+1:ℕ):ℝ))
    0 (dyadicValue b (U^2*A/(2^b)^2)-(dyadicValue b U)^2*dyadicValue b A)
  simp only [sub_zero,zero_sub,abs_neg] at ht
  have heq:dyadicValue b (2^b/(2*j+1))-dyadicValue b (U^2*A/(2^b)^2)-
      (1/((2*j+1:ℕ):ℝ)-(dyadicValue b U)^2*dyadicValue b A)=
      (dyadicValue b (2^b/(2*j+1))-1/((2*j+1:ℕ):ℝ))-
        (dyadicValue b (U^2*A/(2^b)^2)-(dyadicValue b U)^2*dyadicValue b A):=by ring
  rw [heq]
  linarith
lemma Tv (U b j m:ℕ) (hU:2*U ≤ 2^b):
    |dyadicValue b (cN U b j m)-kU (dyadicValue b U) j m| ≤
      3*((2:ℝ)^b)⁻¹:=by
  have hU':U ≤ 2^b:=by omega
  have hx0:=xJ b U
  have hx1:dyadicValue b U ≤ 1/2:=by
    unfold dyadicValue
    apply (div_le_iff₀ (by positivity:(0:ℝ) < 2^b)).mpr
    have hh:(2:ℝ)*U ≤ (2:ℝ)^b:=by exact_mod_cast hU
    linarith
  have hx2:(dyadicValue b U)^2 ≤ 1/4:=by nlinarith
  induction m generalizing j with
  | zero=> simp [cN,kU,dyadicValue]
  | succ m ih=>
    let A:=dyadicValue b (cN U b (j+1) m)
    let H:=kU (dyadicValue b U) (j+1) m
    let B:ℝ:=1/((2*j+1:ℕ):ℝ)-(dyadicValue b U)^2*A
    have he:=MM U b j m hU'
    have htail:|B-kU (dyadicValue b U) j (m+1)| ≤
        (1/4)*(3*((2:ℝ)^b)⁻¹):=by
      have hi:=ih (j+1)
      have heq:B-kU (dyadicValue b U) j (m+1)=
          -(dyadicValue b U)^2*(A-H):=by unfold B kU;dsimp only [H];ring
      rw [heq,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hx2 hi (abs_nonneg _) (by norm_num)
    have ht:=abs_sub_le (dyadicValue b (cN U b j (m+1))) B
      (kU (dyadicValue b U) j (m+1))
    have hd:(0:ℝ) ≤ ((2:ℝ)^b)⁻¹:=by positivity
    linarith
end
section
lemma PM (m:ℕ) (t u δ:ℝ)
    (ht:0 ≤ t) (ht1:t ≤ 1) (hu:0 ≤ u) (hu1:u ≤ 1/2)
    (he:|u-halfAngleParameter t| ≤ δ):
    |4*arctanPolynomial m u-2*ZaW t| ≤ 4*δ+4*(1/4:ℝ)^m:=by
  have hpoly:=Vz m u hu hu1
  have hred:=RV t ht ht1
  have hLip:=Zb (halfAngleParameter t) u
  have ha:|ZaW u-ZaW (halfAngleParameter t)| ≤ δ:=hLip.trans he
  have heq:4*arctanPolynomial m u-2*ZaW t=
      4*(arctanPolynomial m u-ZaW u)+
        4*(ZaW u-ZaW (halfAngleParameter t)):=by linarith
  rw [heq]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ) ≤ 4)]
  linarith
lemma Z2 (x y a:ℝ) (hy:a ≤ y):|max x a-y| ≤ |x-y|:=by
  by_cases hx:a ≤ x
  · rw [max_eq_left hx]
  · have hxy:x ≤ y:=by linarith
    rw [max_eq_right (by linarith),abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
lemma Z1 (x y a:ℝ) (hy:y ≤ a):|min x a-y| ≤ |x-y|:=by
  by_cases hx:x ≤ a
  · rw [min_eq_left hx]
  · have hxy:y ≤ x:=by linarith
    rw [min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
lemma XO (x y:ℝ) (hy:0 ≤ y) (hy2:y ≤ 2):
    |clampAngle x-y| ≤ |x-y|:=
  (Z1 (max x 0) y 2 hy2).trans (Z2 x y 0 hy)
lemma PL (t:ℝ) (ht:0 ≤ t) (ht1:t ≤ 1):
    0 ≤ 2*ZaW t ∧ 2*ZaW t ≤ 2:=by
  have h0:=Real.arctan_nonneg.mpr ht
  have h1:ZaW t ≤ ZaW 1:=Real.arctan_le_arctan_iff.mpr ht1
  rw [Real.arctan_one] at h1
  have hpi:=Real.pi_lt_four
  constructor <;> linarith
end
section
lemma Xc (x y:ℝ):|clampAngle x-clampAngle y| ≤ |x-y|:=by
  have hm:=abs_min_sub_min_le_max (max x 0) 2 (max y 0) 2
  simp only [sub_self,abs_zero] at hm
  rw [max_eq_left (abs_nonneg (max x 0-max y 0))] at hm
  exact hm.trans (abs_max_sub_max_le_abs x y 0)
lemma Ob (U b m:ℕ) (hU:2*U ≤ 2^b):
    |dyadicValue b (jI U b m)-
      clampAngle (4*arctanPolynomial m (dyadicValue b U))| ≤ 7*((2:ℝ)^b)⁻¹:=by
  let A:=cN U b 0 m
  let θ:=dyadicValue b (4*U*A/2^b)
  let P:=4*arctanPolynomial m (dyadicValue b U)
  have he:=yD (4*U*A) (2^b) b (by positivity)
  have he':|θ-4*dyadicValue b U*dyadicValue b A| < ((2:ℝ)^b)⁻¹:=by
    dsimp only [θ]
    convert he using 2
    unfold dyadicValue
    push_cast
    field_simp
  have hpoly:=Tv U b 0 m hU
  have hu0:=xJ b U
  have hu1:dyadicValue b U ≤ 1/2:=by
    unfold dyadicValue
    apply (div_le_iff₀ (by positivity:(0:ℝ) < 2^b)).mpr
    have h:(2:ℝ)*U ≤ (2:ℝ)^b:=by exact_mod_cast hU
    linarith
  have hm:|4*dyadicValue b U*dyadicValue b A-P| ≤ 6*((2:ℝ)^b)⁻¹:=by
    have heq:4*dyadicValue b U*dyadicValue b A-P=
        4*dyadicValue b U*(dyadicValue b A-kU (dyadicValue b U) 0 m):=by
      dsimp only [P]
      rw [UC]
      ring
    rw [heq,abs_mul,abs_of_nonneg (by positivity:0 ≤ 4*dyadicValue b U)]
    calc
      _ ≤ 4*dyadicValue b U*(3*((2:ℝ)^b)⁻¹):=by gcongr
      _ ≤ 6*((2:ℝ)^b)⁻¹:=by nlinarith [inv_nonneg.mpr (by positivity:(0:ℝ) ≤ 2^b)]
  have hθ:|θ-P| ≤ 7*((2:ℝ)^b)⁻¹:=by
    have ht:=abs_sub_le θ (4*dyadicValue b U*dyadicValue b A) P
    linarith
  have hclamp:dyadicValue b (jI U b m)=clampAngle θ:=by
    unfold jI dyadicValue clampAngle
    rw [Nat.cast_min,← min_div_div_right (by positivity:(0:ℝ) ≤ 2^b)]
    have hzero:0 ≤ θ:=xJ _ _
    rw [max_eq_left hzero]
    congr 1
    push_cast
    field_simp
  rw [hclamp]
  exact (Xc θ P).trans hθ
lemma Ks (p q b m:ℕ) (hq:0 < q) (hpq:p ≤ q) (hb:0 < b):
    |dyadicValue b (jI (c4 p q b) b m)-
      2*ZaW (Zac (((q-p:ℕ):ℝ)/(q:ℝ))/(1+Zac ((p:ℝ)/(q:ℝ))))| ≤
        39*((2:ℝ)^b)⁻¹+4*(1/4:ℝ)^m:=by
  let t:=Zac (((q-p:ℕ):ℝ)/(q:ℝ))/(1+Zac ((p:ℝ)/(q:ℝ)))
  have ht:0 ≤ t:=by dsimp only [t];positivity
  have ht1:t ≤ 1:=by
    have hqR:(0:ℝ) < q:=by exact_mod_cast hq
    have hs:Zac (((q-p:ℕ):ℝ)/(q:ℝ)) ≤ 1:=
      Real.sqrt_le_one.mpr ((div_le_one hqR).mpr (by exact_mod_cast ZcC q p))
    dsimp only [t]
    apply (div_le_one (by positivity)).mpr
    linarith [ZbE ((p:ℝ)/(q:ℝ))]
  obtain ⟨hu0,hu1,he⟩:=J8 p q b hq hpq hb
  have hU:2*c4 p q b ≤ 2^b:=by
    have:(c4 p q b:ℝ) ≤ (2:ℝ)^b/2:=by
      unfold dyadicValue at hu1
      have hh:=(div_le_iff₀ (by positivity:(0:ℝ) < (2:ℝ)^b)).mp hu1
      linarith
    exact_mod_cast (show (2:ℝ)*c4 p q b ≤ (2:ℝ)^b by linarith)
  have hround:=Ob (c4 p q b) b m hU
  have hpoly:=PM m t (dyadicValue b (c4 p q b))
    (8*((2:ℝ)^b)⁻¹) ht ht1 hu0 hu1 he
  obtain ⟨hθ0,hθ2⟩:=PL t ht ht1
  have hc:=XO (4*arctanPolynomial m (dyadicValue b (c4 p q b)))
    (2*ZaW t) hθ0 hθ2
  have htri:=abs_sub_le (dyadicValue b (jI (c4 p q b) b m))
    (clampAngle (4*arctanPolynomial m (dyadicValue b (c4 p q b)))) (2*ZaW t)
  change |dyadicValue b (jI (c4 p q b) b m)-2*ZaW t| ≤ _
  linarith
lemma MI (b:ℕ):
    39*((2:ℝ)^(b+8))⁻¹+4*(1/4:ℝ)^(b+2) ≤ ((2:ℝ)^b)⁻¹:=by
  have hp:(1/4:ℝ)^b ≤ (1/2:ℝ)^b:=by gcongr <;> norm_num
  have hn:(0:ℝ) ≤ (1/2:ℝ)^b:=by positivity
  rw [pow_add,pow_add,mul_inv_rev]
  norm_num
  simp only [one_div_pow,inv_eq_one_div] at *
  nlinarith only [hp,hn]
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
lemma Tl (j:ℕ):(md j).length=5:=rfl
lemma hornerLoopProgram_length (j m:ℕ):(e4 j m).length=5*m:=by
  induction m generalizing j with
  | zero=> rfl
  | succ m ih=> rw [e4,ZbP,ih,Tl];omega
lemma w5 {R:ℕ} (xs ys:List (ArithmeticInstruction R))
    (x:Fin R → ℕ):
    bS (xs++ys) x=bS ys (bS xs x):=
  Zde
lemma ArithmeticSafe.append {R:ℕ} (L:ℕ) (xs ys:List (ArithmeticInstruction R))
    (x:Fin R → ℕ) (hx:ArithmeticSafe L xs x)
    (hy:ArithmeticSafe L ys (bS xs x)):ArithmeticSafe L (xs++ys) x:=by
  induction xs generalizing x with
  | nil=> exact hy
  | cons I xs ih=> exact ⟨hx.1,ih _ hx.2 hy⟩
lemma hornerStepProgram_preserves (j:ℕ) (x:Fin 32 → ℕ) (i:Fin 32)
    (adm:i ≠ 23) (adl:i ≠ 24) (adk:i ≠ 25) (adi:i ≠ 27) (adh:i ≠ 28):
    bS (md j) x i=x i:=by
  simp [md,bS,i_,ArithmeticInstruction.natStep,
    Zax,adm,adl,adk,adi,adh]
lemma Tk (j b U A:ℕ) (x:Fin 32 → ℕ)
    (hx2:x 2=2^b) (hx3:x 3=(2^b)^2) (aba:x 26=U^2) (aaH:x 23=A):
    bS (md j) x 23=2^b/(2*j+1)-U^2*A/(2^b)^2:=by
  simp [md,bS,i_,ArithmeticInstruction.natStep,
    WordOp.natValue,Zag,hx2,hx3,aba,aaH]
lemma Va (L j b U A:ℕ) (x:Fin 32 → ℕ)
    (hx2:x 2=2^b) (hx3:x 3=(2^b)^2) (aba:x 26=U^2) (aaH:x 23=A)
    (hU:U ≤ 2^b) (hA:A ≤ 2^b/(2*(j+1)+1))
    (hb:3*b+1 ≤ L) (hj:2*j+1 < 2^L):
    ArithmeticSafe L (md j) x:=by
  have hS:2^b < 2^L:=Zcr (by decide) (by omega)
  have hA':A ≤ 2^b:=hA.trans (ZcN _ _)
  have hprod:U^2*A < 2^L:=by
    calc
      _ ≤ (2^b)^2*2^b:=by gcongr
      _=2^(3*b):=by rw [← pow_succ,← pow_mul];congr 1;omega
      _ < 2^L:=Zcr (by decide) (by omega)
  have hquot:U^2*A/(2^b)^2 ≤ 2^b/(2*j+1):=by
    calc
      _ ≤ (2^b)^2*A/(2^b)^2:=by gcongr
      _=A:=Nat.mul_div_cancel_left _ (by positivity)
      _ ≤ 2^b/(2*(j+1)+1):=hA
      _ ≤ 2^b/(2*j+1):=Nat.div_le_div_left (by omega) (by omega)
  have hbase:2^b/(2*j+1) < 2^L:=(ZcN _ _).trans_lt hS
  have ab7:U^2*A/(2^b)^2 < 2^L:=hquot.trans_lt hbase
  have hsub:2^b/(2*j+1)-U^2*A/(2^b)^2 < 2^L:=(ZcC _ _).trans_lt hbase
  simp [md,i_,ArithmeticSafe,ArithmeticInstruction.Safe,
    ArithmeticInstruction.natStep,WordOp.valid,WordOp.natValue,Zag,
    hx2,hx3,aba,aaH]
  exact ⟨hj,⟨hbase,⟨hprod,⟨ab7,⟨hquot,hsub⟩⟩⟩⟩⟩
lemma wI (j m:ℕ) (x:Fin 32 → ℕ) (i:Fin 32)
    (adm:i ≠ 23) (adl:i ≠ 24) (adk:i ≠ 25) (adi:i ≠ 27) (adh:i ≠ 28):
    bS (e4 j m) x i=x i:=by
  induction m generalizing j with
  | zero=> rfl
  | succ m ih=>
    rw [e4,w5,
      hornerStepProgram_preserves _ _ _ adm adl adk adi adh,ih]
lemma hornerLoopProgram_result (j m b U:ℕ) (x:Fin 32 → ℕ)
    (hx2:x 2=2^b) (hx3:x 3=(2^b)^2) (aba:x 26=U^2) (aaH:x 23=0):
    bS (e4 j m) x 23=cN U b j m:=by
  induction m generalizing j with
  | zero=> exact aaH
  | succ m ih=>
    let y:=bS (e4 (j+1) m) x
    have hy2:y 2=2^b:=(wI _ _ x 2 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx2
    have hy3:y 3=(2^b)^2:=(wI _ _ x 3 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx3
    have aa_:y 26=U^2:=(wI _ _ x 26 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans aba
    rw [e4,w5]
    exact Tk j b U (cN U b (j+1) m) y hy2 hy3 aa_ (ih _)
lemma hornerLoopProgram_safe (L j m b U:ℕ) (x:Fin 32 → ℕ)
    (hx2:x 2=2^b) (hx3:x 3=(2^b)^2) (aba:x 26=U^2) (aaH:x 23=0)
    (hU:U ≤ 2^b) (hb:3*b+1 ≤ L) (hj:2*(j+m)+1 < 2^L):
    ArithmeticSafe L (e4 j m) x:=by
  induction m generalizing j with
  | zero=> trivial
  | succ m ih=>
    let y:=bS (e4 (j+1) m) x
    have hy2:y 2=2^b:=(wI _ _ x 2 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx2
    have hy3:y 3=(2^b)^2:=(wI _ _ x 3 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx3
    have aa_:y 26=U^2:=(wI _ _ x 26 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans aba
    have abU:y 23=cN U b (j+1) m:=
      hornerLoopProgram_result _ _ _ _ x hx2 hx3 aba aaH
    rw [e4]
    apply ArithmeticSafe.append
    · exact ih (j+1) (by convert hj using 1 <;> omega)
    · exact Va L j b U (cN U b (j+1) m) y
        hy2 hy3 aa_ abU hU (Au _ _ _ _ hU) hb (by omega)
end
section
namespace BooleanPrograms
lemma Ld {R:ℕ} (d:Fin R) (sources:List (Fin R))
    (x:Fin R → ℕ) (hd:∀ j ∈ sources,j ≠ d):
    bS (kq d sources) x d=x d*(sources.map x).prod:=by
  induction sources generalizing x with
  | nil=> simp [kq,bS]
  | cons j sources ih=>
    let y:=(kz d j).natStep x
    change bS (kq d sources) y d=_
    rw [ih y (by intro k hk;exact hd k (by simp [hk]))]
    have hm:sources.map y=sources.map x:=by
      apply List.map_congr_left
      intro k hk
      exact Zax (hd k (by simp [hk])) _ _
    rw [hm]
    have hy:y d=x d*x j:=by simp [y,kz,ArithmeticInstruction.natStep,WordOp.natValue]
    rw [hy]
    simp only [ZcE,Zcc,mul_assoc]
lemma NS {R:ℕ} (d:Fin R) (sources:List (Fin R))
    (x:Fin R → ℕ) (B N t L:ℕ) (hB:1 ≤ B) (hN:t+sources.length ≤ N)
    (ZY:B^N < 2^L) (hx:x d ≤ B^t)
    (hs:∀ j ∈ sources,x j ≤ B) (hd:∀ j ∈ sources,j ≠ d):
    ArithmeticSafe L (kq d sources) x:=by
  induction sources generalizing x t with
  | nil=> trivial
  | cons j sources ih=>
    have hprod:x d*x j ≤ B^(t+1):=by
      rw [pow_succ]
      exact Zdf hx (hs j (by simp))
    have hlt:x d*x j < 2^L:=hprod.trans_lt
      ((Zbo hB (by simp only [ZaD] at hN;omega)).trans_lt ZY)
    change (True ∧ x d*x j < 2^L) ∧
      ArithmeticSafe L (kq d sources) ((kz d j).natStep x)
    refine ⟨⟨trivial,hlt⟩,?_⟩
    apply ih _ (t+1) (by simp only [ZaD] at hN;omega)
    · simpa [kz,ArithmeticInstruction.natStep,WordOp.natValue] using hprod
    · intro k hk
      rw [show (kz d j).natStep x k=x k from Zax (hd k (by simp [hk])) _ _]
      exact hs k (by simp [hk])
    · intro k hk;exact hd k (by simp [hk])
end BooleanPrograms
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma SV (N:ℕ):(mb N).length=N:=by
  simp [mb,kq]
lemma XG (N L:ℕ) (hN:0 < N) (hL:0 < L):aj (@rR N L) (3*L):=by
  let lookup:Fin (N+1)×Fin L → Sum (Fin L) (Fin N×Fin L):=fun p=>
    ZbQ (Zaq p.2) (fun i=> Zar (i,p.2)) p.1
  have hc:aj (fun _:((Fin N×Fin L) → Bool)=>
      fun j:Fin L=> Zay 1 j.val) (3*L):=by
    have h:=x8 (fun _:((Fin N×Fin L) → Bool)=> fun j:Fin L=> Zay 1 j.val)
      (fun j=> hp_const ((⟨0,hN⟩:Fin N),(⟨0,hL⟩:Fin L)) (Zay 1 j.val))
    simpa only [Zbn] using h
  have h:=hp_map (xi hc (hp_wire (id:Fin N×Fin L → Fin N×Fin L))) lookup
  convert h using 1
  · funext x p
    rcases p with ⟨r,j⟩
    cases r using ZbQ <;> rfl
  · omega
lemma RQ (N L:ℕ) (hN:0 < N) (hL:0 < L):
    aj (@tx N L) (qL N L):=by
  have h:=hp_map (hp_comp (XG N L hN hL)
    (Eg (R:=N+1) (q:=L) (0,⟨0,hL⟩) hL (mb N)))
    (fun j:Fin L=> ((0:Fin (N+1)),j))
  convert h using 1
  · rfl
  · rw [SV]
    rfl
lemma T9 {N L:ℕ} (x:(Fin N×Fin L) → Bool) (hL:0 < L):
    dC (rR x)=ZbQ 1 (fun i=> af (fun j=> x (i,j))):=by
  funext r
  cases r using ZbQ with
  | zero=>
    change af (fun j:Fin L=> Zay 1 j.val)=1
    rw [Bc,Zbj]
    exact ZeQ hL.ne'
  | succ i=> rfl
lemma Fz {N L:ℕ} (x:(Fin N×Fin L) → Bool) (B:ℕ)
    (hB:1 ≤ B) (hL:0 < L) (ZY:B^N < 2^L)
    (hx:∀ i,af (fun j=> x (i,j)) ≤ B):
    af (tx x)=∏ i:Fin N,af (fun j=> x (i,j)):=by
  let v:Fin (N+1) → ℕ:=ZbQ 1 (fun i=> af (fun j=> x (i,j)))
  have hv:dC (rR x)=v:=T9 x hL
  have aav:∀ j ∈ ZbF (fun i:Fin N=> i.succ),j ≠ (0:Fin (N+1)):=by
    intro j hj
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
    exact Fin.succ_ne_zero i
  have hs:ArithmeticSafe L (mb N) v:=by
    apply NS 0 _ v B N 0 L hB
    · simp
    · exact ZY
    · rfl
    · intro j hj
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
      exact hx i
    · exact aav
  have he:=congrFun (Ax (mb N) (rR x)
    (by rwa [hv])) 0
  rw [hv] at he
  change af (tx x)=bS (mb N) v 0 at he
  rw [mb,Ld _ _ _ aav] at he
  simp only [v,ZeR,one_mul,Zet,List.prod_ofFn,Zbe,Zeu] at he
  exact he
end BooleanPrograms
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma A1 {q:ℕ} (b:Fin q → Bool):g8 b ≤ q:=by
  calc
    _ ≤ ∑ i:Fin q,1:=ZbV (fun i hi=> by cases b i <;> decide)
    _=q:=by simp
lemma ZL {q:ℕ} (b:Fin (q+1) → Bool):
    g8 b=g8 (fun i=> b i.castSucc)+(b (Zal q)).toNat:=by
  exact ZfN _
lemma hp_mux {ι:Type} (c:ι) {f g:(ι → Bool) → Unit → Bool} {a b:ℕ}
    (hf:aj f a) (hg:aj g b):
    aj (fun x (_:Unit)=> if x c then f x () else g x ()) (a+b+4):=by
  have hc:=hp_wire (fun _:Unit=> c)
  have hp:=hp_scalar_op (hp_mul hc hf) (hp_mul (hp_neg hc) hg) .or
  convert hp using 1
  · funext x u
    dsimp only [Zbe,um]
    cases x c <;> cases f x () <;> cases g x () <;> rfl
  · omega
lemma Ul {ι:Type} (i₀:ι) {q:ℕ} (a:Fin q → ι):
    aj (fun x=> pF (fun j=> x (a j))) (20*(q+1)^2):=by
  induction q with
  | zero=>
    have h:=x8 (n:=1) (fun _ (_:Fin 1)=> true) (fun _=> hp_const i₀ true)
    apply hp_mono (a:=1*3) _ (by norm_num)
    convert h using 1
    funext x j
    have hj:j.val=0:=by omega
    simp [pF,g8,hj]
  | succ q ih=>
    have hlo:=ih (fun j=> a j.castSucc)
    have hall:=xi hlo (hp_wire (fun _:Unit=> a (Zal q)))
    let input:=Sum (Fin (q+1)) Unit
    let lower:Fin (q+2) → (input → Bool) → Unit → Bool:=
      fun j x _=> if h:j.val < q+1 then x (Zaq ⟨j.val,h⟩) else false
    let previous:Fin (q+2) → (input → Bool) → Unit → Bool:=
      fun j x _=> if h:0 < j.val then x (Zaq ⟨j.val-1,by omega⟩) else false
    have hl (j:Fin (q+2)):aj (lower j) 3:=by
      dsimp only [lower]
      split_ifs with hj
      · exact hp_mono (hp_wire (fun _:Unit=> (Zaq (⟨j.val,hj⟩:Fin (q+1)):input))) (by omega)
      · exact hp_const (Zar ()) false
    have hp (j:Fin (q+2)):aj (previous j) 3:=by
      dsimp only [previous]
      split_ifs with hj
      · exact hp_mono (hp_wire (fun _:Unit=> (Zaq (⟨j.val-1,by have:=j.isLt;omega⟩:Fin (q+1)):input))) (by omega)
      · exact hp_const (Zar ()) false
    have hn:=x8 (fun x j=> if x (Zar ()) then previous j x () else lower j x ())
      (fun j=> hp_mux (Zar ()) (hp j) (hl j))
    have hc:=hp_comp hall hn
    apply hp_mono (a:=20*(q+1)^2+0+(q+2)*(3+3+4)) _ (by nlinarith)
    convert hc using 1
    funext x j
    dsimp only [pF,Zbt,ZaP,lower,previous,Zbe]
    rw [ZL]
    have hcount:=A1 (fun i=> x (a i.castSucc))
    by_cases hb:x (a (Zal q))=true
    · simp only [hb,if_pos rfl,ite_true,Bool.toNat_true]
      by_cases hj:0 < j.val
      · simp only [dif_pos hj]
        congr 1
        apply propext
        omega
      · simp only [dif_neg hj,decide_eq_false_iff_not]
        omega
    · have hbf:x (a (Zal q))=false:=by
        cases he:x (a (Zal q)) <;> simp_all
      simp only [hbf,Zbf,if_false,Bool.toNat_false,ZbG]
      by_cases hj:j.val < q+1
      · simp only [dif_pos hj]
      · simp only [dif_neg hj,decide_eq_false_iff_not]
        omega
end BooleanPrograms
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Uv {q r:ℕ} (b:Fin q → Bool) (t:Fin r):
    ur (pF b) t=Zay (g8 b) t.val:=by
  let j₀:Fin (q+1):=⟨g8 b,by have:=A1 b;omega⟩
  unfold ur
  rw [Zbw j₀]
  · have hj:pF b j₀=true:=by simp [pF,j₀]
    rw [hj]
    change (if Zay (g8 b) t.val then true else false)=Zay (g8 b) t.val
    cases Zay (g8 b) t.val <;> rfl
  · intro j hj hne
    have he:g8 b≠j.val:=by
      intro h
      apply hne
      apply Zak
      exact h.symm
    have hjf:pF b j=false:=by simp [pF,he]
    rw [hjf]
    split_ifs <;> exact dY
  · simp
lemma Zr {q r:ℕ}:
    aj (fun u=> ur (q:=q) (r:=r) u) (r*(7*(q+1)+3)):=by
  have H (t:Fin r) (j:Fin (q+1)):aj
      (fun u (_:Unit)=> if Zay j.val t.val then u j else false) 3:=by
    by_cases hj:Zay j.val t.val=true
    · convert hp_mono (hp_wire (fun _:Unit=> j)) (by omega:0 ≤ 3) using 1
      funext u z
      simp only [if_pos hj,Zbe]
    · convert hp_const (⟨0,by omega⟩:Fin (q+1)) false using 1
      funext u z
      simp only [if_neg hj]
  have HH (t:Fin r):=aaM (⟨0,by omega⟩:Fin (q+1))
    (fun u j=> if Zay j.val t.val then u j else false) (H t)
  have h:=x8 (fun u t=> ur (r:=r) u t) HH
  convert h using 1 <;> ring
lemma E3 {ι:Type} (i₀:ι) {q r:ℕ} (a:Fin q → ι):
    aj (fun x (t:Fin r)=> Zay (g8 (fun j=> x (a j))) t.val)
      (20*(q+1)^2+r*(7*(q+1)+3)):=by
  have h:=hp_comp (Ul i₀ a) (Zr (q:=q) (r:=r))
  convert h using 1
  funext x t
  exact (Uv _ _).symm
end BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
lemma HI {a b:ℕ} (C:Circuit a b):Zcd (dN C):=by
  intro x y h
  funext i
  have he:=congrFun h (⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩:Fin C.wires)
  simpa only [dN,dif_pos i.isLt] using he
lemma xU {a b:ℕ} (C:Circuit a b) (x:Bits C.wires) (y:Bits a):
    inputEmbedding C x y=if x=dN C y then 1 else 0:=by
  have he:((∀ i:Fin a,x ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩=y i) ∧
      (∀ i:Fin C.wires,a ≤ i.val → x i=false)) ↔ x=dN C y:=by
    constructor
    · intro h
      funext t
      by_cases ht:t.val < a
      · simpa only [dN,dif_pos ht] using h.1 ⟨t.val,ht⟩
      · simpa only [dN,dif_neg ht] using h.2 t (ZdN ht)
    · rintro rfl
      constructor
      · intro i; simp only [dN,dif_pos i.isLt]
      · intro i hi; simp only [dN,dif_neg (Nat.not_lt.mpr hi)]
  simp only [inputEmbedding,he]
end
section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder InnerProductSpace
end
section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma wN {a b c:ℕ} (C:Circuit a b) (D:Circuit b c):
    circuitSize (b8 C D)=circuitSize C + circuitSize D:=by
  simp only [circuitSize,b8,ZbP,ZcQ]
  omega
lemma Hw {a b c:ℕ} (C:Circuit a b) (D:Circuit b c) (i:Fin b):
    kL C D ⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩=lD C D (C.output i):=by
  simp only [kL,Zas,dif_pos i.isLt,lD]
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma Vn {a b c:ℕ} (C:Circuit a b) (D:Circuit b c):
    circuitUnitary (b8 C D)=
      aP (kL C D) (circuitUnitary D) *
        aP (lD C D) (circuitUnitary C):=by
  change ((C.gates.map (wx (lD C D))) ++
    (D.gates.map (wx (kL C D)))).foldl (fun U g=> gateMatrix g * U) 1=_
  rw [Zde,pU,vG,vG]
  rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open QAlgorithms Matrix
lemma Sm {w:ℕ} (op:BoolOp) (a b t:Fin w) (ha:a≠t) (hb:b≠t):
    (j_ op a b t ha hb).length ≤ 3:=by cases op <;> simp [j_]
lemma TI {w:ℕ} (op:BoolOp) (a b t:Fin w) (ha:a≠t) (hb:b≠t)
    (x:Bits w):
    ar (j_ op a b t ha hb) x=
      Zag x t (ZaG (BooleanPrograms.opValue op (x a) (x b)) (x t)):=by
  funext i
  by_cases hi:i=t
  · subst i
    cases op <;>
      simp only [j_,ar,ZcL,Zez,
        Zbi,ZdU,bX,mH,iJ,o3,
        ZaQ,Zag,ha,hb,
        BooleanPrograms.opValue]
    all_goals cases x a <;> cases x b <;> cases x t <;> rfl
  · cases op <;>
      simp [j_,ar,bX,mH,
        iJ,o3,Zag,hi]
lemma UU {w:ℕ} (op:eH w):
    (bX op).symm=bX op:=by cases op <;> rfl
lemma x5 {w:ℕ} (ops:List (eH w)):
    ar ops.reverse=(ar ops).symm:=by
  induction ops with
  | nil=> rfl
  | cons op ops ih=>
    rw [List.reverse_cons,cQ,ih]
    change (ar ops).symm.trans (bX op)=_
    have hc:ar (op::ops)=
        (bX op).trans (ar ops):=by
      have h:=cQ [op] ops
      exact h
    rw [hc,Equiv.symm_trans,UU]
lemma FT {w:ℕ} (ops:List (eH w)) (x:Bits w):
    ar ops.reverse (ar ops x)=x:=by
  rw [x5,Zah]
lemma NH {w q:ℕ} (op:eH w) (h:fL q op)
    (x:Bits w) (i:Fin w) (hi:q ≤ i.val):bX op x i=x i:=by
  cases op with
  | bitNot t=>
    have ht:i≠t:=by intro he;subst i;exact (not_lt_of_ge hi) h
    simp [bX,mH,Zag,ht]
  | bitXor a t hat=>
    have ht:i≠t:=by intro he;subst i;exact (not_lt_of_ge hi) h.2
    simp [bX,iJ,Zag,ht]
  | bitAndXor a b t hat hbt=>
    have ht:i≠t:=by intro he;subst i;exact (not_lt_of_ge hi) h.2.2
    simp [bX,o3,Zag,ht]
lemma SQ {w q:ℕ} (op:eH w) (h:fL q op)
    (x y:Bits w) (hxy:∀ i:Fin w,i.val < q → x i=y i)
    (i:Fin w) (hi:i.val < q):bX op x i=bX op y i:=by
  cases op with
  | bitNot t=>
    have ht:=hxy t h
    simp [bX,mH,Zag,ht,hxy i hi]
  | bitXor a t hat=>
    have ha:=hxy a h.1
    have ht:=hxy t h.2
    simp [bX,iJ,Zag,ha,ht,hxy i hi]
  | bitAndXor a b t hat hbt=>
    have ha:=hxy a h.1
    have hb:=hxy b h.2.1
    have ht:=hxy t h.2.2
    simp [bX,o3,Zag,ha,hb,ht,hxy i hi]
lemma zs {w q:ℕ} (ops:List (eH w))
    (h:∀ op ∈ ops,fL q op) (x:Bits w) (i:Fin w) (hi:q ≤ i.val):
    ar ops x i=x i:=by
  induction ops generalizing x with
  | nil=> rfl
  | cons op ops ih=>
    rw [e7,Zbi,
      ih (fun g hg=> h g (ZfS _ hg)),NH op (h op (by simp)) x i hi]
lemma Bo {w q:ℕ} (ops:List (eH w))
    (h:∀ op ∈ ops,fL q op) (x y:Bits w)
    (hxy:∀ i:Fin w,i.val < q → x i=y i) (i:Fin w) (hi:i.val < q):
    ar ops x i=ar ops y i:=by
  induction ops generalizing x y with
  | nil=> exact hxy i hi
  | cons op ops ih=>
    rw [e7,Zbi,Zbi]
    exact ih (fun g hg=> h g (ZfS _ hg)) _ _
      (SQ op (h op (by simp)) x y hxy)
end
section
open QAlgorithms Matrix
lemma QC (g:BoolGate) (xs:List Bool):
    BooleanPrograms.opValue g.op (xs.getD g.a false) (xs.getD (nJ g) false)=g.value xs:=by
  cases hg:g.op <;> simp [nJ,BooleanPrograms.opValue,BoolGate.value,hg]
lemma Sl {w N:ℕ} (gs:List BoolGate)
    (h:BooleanPrograms.Good N gs) (hf:N+gs.length ≤ w):
    (ir N gs h hf).length ≤ 3*gs.length:=by
  induction gs generalizing N with
  | nil=> simp [ir]
  | cons g gs ih=>
    simp only [ir,ZbP,ZaD]
    have hh:=Sm g.op
      (⟨g.a,by have:=(jy h).1;simp only [ZaD] at hf;omega⟩:Fin w)
      (⟨nJ g,by have:=me g (jy h);simp only [ZaD] at hf;omega⟩:Fin w)
      (⟨N,by simp only [ZaD] at hf;omega⟩:Fin w)
    have ht:=ih (N:=N+1) (rD h) (by simp only [ZaD] at hf;omega)
    have hh':=hh (by intro he;have:=congrArg ZaV he;have:=(jy h).1;dsimp at *;omega)
      (by intro he;have:=congrArg ZaV he;have:=me g (jy h);dsimp at *;omega)
    omega
lemma Vx {w N:ℕ} (g:BoolGate) (xs:List Bool) (hx:xs.length=N)
    (hh:g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N)) (hN:N < w):
    ar (j_ g.op
      (⟨g.a,lt_trans hh.1 hN⟩:Fin w)
      (⟨nJ g,lt_trans (me g hh) hN⟩:Fin w)
      (⟨N,hN⟩:Fin w) (by intro h;have:=congrArg ZaV h;dsimp at this;omega)
      (by intro h;have he:=congrArg ZaV h;change nJ g=N at he;have:=me g hh;omega))
      (ko w xs)=ko w (xs++[g.value xs]):=by
  rw [TI]
  funext i
  by_cases hi:i.val=N
  · have hit:i=(⟨N,hN⟩:Fin w):=Zak hi
    subst i
    simp only [ZaK,ko]
    rw [QC,Zfd xs false (by omega),ZdV]
    rw [List.getD_append_right xs _ false N (by omega)]
    simp [hx]
  · rw [Zax (by intro he;exact hi (congrArg ZaV he))]
    dsimp only [ko]
    by_cases hil:i.val < xs.length
    · exact (List.getD_append xs _ false i.val hil).symm
    · rw [Zfd xs false (by omega),Zfd (xs++[g.value xs]) false (by simp only [ZbP,ZfJ];omega)]
lemma booleanListProgram_pad {w N:ℕ} (gs:List BoolGate)
    (h:BooleanPrograms.Good N gs) (hf:N+gs.length ≤ w)
    (xs:List Bool) (hx:xs.length=N):
    ar (ir N gs h hf) (ko w xs)=
      ko w (BooleanPrograms.values xs gs):=by
  induction gs generalizing N xs with
  | nil=> rfl
  | cons g gs ih=>
    rw [ir,cQ,Zbi]
    rw [Vx g xs hx (jy h)]
    exact ih (N:=N+1) (rD h) _ (xs++[g.value xs]) (by simp [hx])
lemma QQ {w q:ℕ} (op:BoolOp) (a b t:Fin w)
    (ha:a≠t) (hb:b≠t) (haq:a.val < q) (hbq:b.val < q) (htq:t.val < q):
    ∀ g ∈ j_ op a b t ha hb,fL q g:=by
  cases op <;> simp [j_,fL,haq,hbq,htq]
lemma QP {w N:ℕ} (gs:List BoolGate)
    (h:BooleanPrograms.Good N gs) (hf:N+gs.length ≤ w):
    ∀ op ∈ ir N gs h hf,fL (N+gs.length) op:=by
  induction gs generalizing N with
  | nil=> simp [ir]
  | cons g gs ih=>
    intro op hop
    rw [ir,List.mem_append] at hop
    rcases hop with hop|hop
    · apply QQ _ _ _ _ _ _ _ _ _ op hop
      · have:=(jy h).1;simp only [ZaD];omega
      · have:=me g (jy h);simp only [ZaD];omega
      · simp only [ZaD];omega
    · have ht:=ih (N:=N+1) (rD h) (by simp only [ZaD] at hf;omega) op hop
      simpa [Zdd,Nat.add_left_comm,ZcM] using ht
end
section
lemma R8 {w m:ℕ} (src:Fin m → Fin w) (dst:Fin m ↪ Fin w)
    (hd:∀ j k,src j≠dst k) (ks:List (Fin m)) (x:Bits w) (i:Fin w)
    (hi:∀ j ∈ ks,i≠dst j):
    ar (k5 src dst hd ks) x i=x i:=by
  induction ks generalizing x with
  | nil=> rfl
  | cons k ks ih=>
    simp only [k5,ZcE,e7,Zbi]
    change ar (k5 src dst hd ks)
      (bX (.bitXor (src k) (dst k) (hd k k)) x) i=_
    rw [ih _ (fun j hj=> hi j (ZfS _ hj))]
    simp [bX,iJ,Zag,hi k (by simp)]
lemma copyWireProgram_target {w m:ℕ} (src:Fin m → Fin w) (dst:Fin m ↪ Fin w)
    (hd:∀ j k,src j≠dst k) (ks:List (Fin m)) (hk:ks.Nodup) (x:Bits w) (j:Fin m):
    ar (k5 src dst hd ks) x (dst j)=
      if j ∈ ks then ZaG (x (src j)) (x (dst j)) else x (dst j):=by
  induction ks generalizing x with
  | nil=> simp [k5,ar]
  | cons k ks ih=>
    simp only [k5,ZcE,e7,Zbi]
    change ar (k5 src dst hd ks)
      (bX (.bitXor (src k) (dst k) (hd k k)) x) (dst j)=_
    rw [ih (List.nodup_cons.mp hk).2]
    have aav:bX (.bitXor (src k) (dst k) (hd k k)) x (src j)=x (src j):=by
      simp [bX,iJ,Zag,hd j k]
    rw [aav]
    by_cases hj:j=k
    · subst k
      have hnot:=(List.nodup_cons.mp hk).1
      simp [hnot,bX,iJ,Zag]
    · have ads:dst j≠dst k:=fun he=> hj (dst.injective he)
      simp [hj,bX,iJ,Zag,ads]
lemma Uy {w m:ℕ} (ops:List (eH w))
    (src:Fin m → Fin w) (dst:Fin m ↪ Fin w) (hd:∀ j k,src j≠dst k):
    (lE ops src dst hd).length=2*ops.length+m:=by
  simp [lE,k5,Nat.two_mul,Zdd,ZcM,Nat.add_left_comm]
lemma Vw {w m q:ℕ} (ops:List (eH w))
    (acA:∀ op ∈ ops,fL q op)
    (src:Fin m → Fin w) (dst:Fin m ↪ Fin w) (hd:∀ j k,src j≠dst k)
    (abR:∀ j,q ≤ (dst j).val) (x:Bits w) (i:Fin w) (hi:i.val < q):
    ar (lE ops src dst hd) x i=x i:=by
  let z:=ar ops x
  have adt:∀ i:Fin w,i.val < q →
      ar (k5 src dst hd (ZeA m)) z i=z i:=by
    intro i hi
    apply R8
    intro j hj he
    have:=abR j
    have hv:=congrArg ZaV he
    omega
  have hr:∀ op ∈ ops.reverse,fL q op:=by simpa using acA
  simp only [lE,cQ,Zbi]
  rw [Bo ops.reverse hr _ z adt i hi]
  exact congrFun (FT ops x) i
lemma Ux {w m q:ℕ} (ops:List (eH w))
    (acA:∀ op ∈ ops,fL q op)
    (src:Fin m → Fin w) (dst:Fin m ↪ Fin w) (hd:∀ j k,src j≠dst k)
    (abR:∀ j,q ≤ (dst j).val) (x:Bits w) (j:Fin m):
    ar (lE ops src dst hd) x (dst j)=
      ZaG (ar ops x (src j)) (x (dst j)):=by
  have hr:∀ op ∈ ops.reverse,fL q op:=by simpa using acA
  simp only [lE,cQ,Zbi]
  rw [zs ops.reverse hr _ (dst j) (abR j),
    copyWireProgram_target src dst hd _ (List.nodup_finRange m)]
  simp only [List.mem_finRange,if_true]
  rw [zs ops acA x (dst j) (abR j)]
end
section
open QAlgorithms Matrix
lemma yS {n m:ℕ} (C:BoolCircuit n m) (hC:C.WellFormed):
    (cG C hC).length ≤ 6*C.size+m:=by
  rw [cG,Uy]
  have h:=Sl (w:=n+C.size+m) C.gates hC.1 (by dsimp [BoolCircuit.size];omega)
  change _ ≤ 6*C.gates.length+m
  omega
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma zL {a b:Type} [Fintype a] [DecidableEq a]
    (e:a ≃ a) (A:Matrix a b ℂ):
    (ah e:Op a)*A=A.submatrix e.symm id:=by
  ext x y
  simp only [Zav,eo,ite_mul,one_mul,zero_mul,
    ← e.symm_apply_eq,ZaY,id_eq]
  simp
lemma NP {a b:ℕ} (C:Circuit a b) (p:Bits C.wires ≃ Bits C.wires)
    (hU:circuitUnitary C=(ah p:Op (Bits C.wires)))
    (x:Bits C.wires) (y:Bits a):
    (circuitUnitary C*inputEmbedding C) x y=if x=p (dN C y) then 1 else 0:=by
  rw [hU,zL]
  simp only [ZaY,id_eq,xU,p.symm_apply_eq]
end
section
open QAlgorithms
lemma Aw {n m:ℕ} (C:BoolCircuit n m) (x:Bits n) (y:Bits m)
    (i:Fin (n+C.size+m)) (hi:i.val < n+C.size):
    c3 C x y i=ko _ (ZbF x) i:=by
  dsimp only [c3,ko]
  by_cases hin:i.val < n
  · simp [hin]
  · rw [dif_neg hin,dif_pos hi]
    exact (Zfd (ZbF x) false (by simp only [ZdW];omega)).symm
lemma zK {n m:ℕ} (C:BoolCircuit n m) (x:Bits n) (y:Bits m) (j:Fin m):
    c3 C x y (gV C j)=y j:=by
  have hn:¬ (n+C.size+j.val < n):=by omega
  have hq:¬ (n+C.size+j.val < n+C.size):=by omega
  simp [c3,gV,hn,hq]
lemma yR {n m:ℕ} (C:BoolCircuit n m) (hC:C.WellFormed)
    (x:Bits n) (y:Bits m):
    ar (cG C hC) (c3 C x y)=
      c3 C x (fun j=> ZaG (C.eval x j) (y j)):=by
  let P:=ir (w:=n+C.size+m) n C.gates hC.1 (by dsimp [BoolCircuit.size];omega)
  have hP:∀ op ∈ P,fL (n+C.size) op:=QP _ _ _
  have abR (j:Fin m):n+C.size ≤ (gV C j).val:=by dsimp [gV];omega
  funext i
  by_cases hi:i.val < n+C.size
  · have h:=Vw P hP (sT C hC) (gV C)
      (booleanSourceTarget_disjoint C hC) abR (c3 C x y) i hi
    change ar (lE P _ _ _) _ i=_
    rw [h,Aw C x y i hi,Aw C x _ i hi]
  · let j:Fin m:=⟨i.val-(n+C.size),by have:=i.isLt;omega⟩
    have he:i=gV C j:=by apply Zak;dsimp [gV,j];omega
    have aav:(sT C hC j).val < n+C.size:=hC.2 j
    have aa5:ar P (c3 C x y) (sT C hC j)=C.eval x j:=by
      rw [Bo P hP _ (ko _ (ZbF x))
        (Aw C x y) _ aav]
      rw [show P=ir n C.gates hC.1 (by dsimp [BoolCircuit.size];omega) from rfl,
        booleanListProgram_pad _ _ _ _ (by simp)]
      rfl
    rw [he]
    change ar (lE P _ _ _) _ _=_
    rw [Ux P hP _ _ _ abR,aa5,zK,zK]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
variable {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
lemma unitaryExtension_intertwines (P:Matrix b a ℂ) (hP:Pᴴ*P=1)
    (U:Op a):bh P U*P=P*U:=by
  unfold bh
  rw [Zfe,Zad,hP,ZaO,Zff,ZaF,
    Zad,hP,ZaO,sub_self,add_zero]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
variable {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
lemma yU (e:a ↪ b) (v:b → ℂ) (i:a):
    ((aa e)ᴴ*ᵥv) i=v (e i):=by
  simp [ZbH,dotProduct,ZaH,aa]
lemma Ki (e:a ↪ b) (v:a → ℂ) (i:a):
    (aa e*ᵥv) (e i)=v i:=by
  simp [ZbH,dotProduct,aa,e.injective.eq_iff]
lemma HU (e:a ↪ b) (v:a → ℂ) (i:b)
    (hi:∀ j,e j≠i):(aa e*ᵥv) i=0:=by
  simp [ZbH,dotProduct,aa,fun j=> Zbg (hi j)]
lemma xp (e:a ↪ b) (U:Op a) (v:b → ℂ) (i:a):
    (bh (aa e) U*ᵥv) (e i)=
      (U*ᵥ(fun j=> v (e j))) i:=by
  have hv:(aa e)ᴴ*ᵥv=(fun j=> v (e j)):=
    funext (yU e v)
  simp only [bh,Matrix.add_mulVec,Matrix.sub_mulVec,ZbW,
    ← Zap,hv,Pi.add_apply,Pi.sub_apply,Ki]
  ring
lemma za (e:a ↪ b) (U:Op a) (v:b → ℂ) (i:b)
    (hi:∀ j,e j≠i):(bh (aa e) U*ᵥv) i=v i:=by
  simp only [bh,Matrix.add_mulVec,Matrix.sub_mulVec,ZbW,
    ← Zap,Pi.add_apply,Pi.sub_apply,HU e _ i hi]
  ring
lemma Nn (i j:b) (hij:i≠j)
    (U:Zab Bool ℂ) (v:b → ℂ):
    ((cv i j hij U:Op b)*ᵥv) i=
      (U:Op Bool) false false*v i+(U:Op Bool) false true*v j:=by
  have h:=xp (db i j hij) (U:Op Bool) v false
  simpa only [cv,ke,db,Zas,
    Zbf,if_false,if_true,ZbH,dotProduct,ZdX,add_comm] using h
lemma L3 (i j:b) (hij:i≠j)
    (U:Zab Bool ℂ) (v:b → ℂ):
    ((cv i j hij U:Op b)*ᵥv) j=
      (U:Op Bool) true false*v i+(U:Op Bool) true true*v j:=by
  have h:=xp (db i j hij) (U:Op Bool) v true
  simpa only [cv,ke,db,Zas,
    Zbf,if_false,if_true,ZbH,dotProduct,ZdX,add_comm] using h
lemma Nm (i j:b) (hij:i≠j)
    (U:Zab Bool ℂ) (v:b → ℂ) (k:b) (hki:k≠i) (hkj:k≠j):
    ((cv i j hij U:Op b)*ᵥv) k=v k:=by
  apply za
  intro t
  cases t
  · simpa [db] using Zbg hki
  · simpa [db] using Zbg hkj
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma matrix_mulVec_basisColumn {a b:Type} [Fintype a] [DecidableEq a]
    (A:Matrix b a ℂ) (j:a):A*ᵥbasisColumn j=(fun i=> A i j):=by
  funext i
  simp [ZbH,dotProduct,ak]
lemma inclusionMatrix_mulVec_basisColumn {a b:Type} [Fintype a] [DecidableEq a]
    [DecidableEq b] (e:a ↪ b) (j:a):
    aa e*ᵥbasisColumn j=ak (e j):=by
  rw [matrix_mulVec_basisColumn]
  funext i
  simp [aa,ak,eq_comm]
lemma eq_update_iff {w:ℕ} (x y:Bits w) (t:Fin w) (b:Bool):
    x=Zag y t b ↔ (∀ s,s≠t → x s=y s) ∧ x t=b:=by
  constructor
  · rintro rfl
    exact ⟨fun s hs=> Zax hs _ _,by simp⟩
  · rintro ⟨h,ht⟩
    funext s
    by_cases hs:s=t
    · subst s
      simpa [Zag] using ht
    · simpa [Zag,hs] using h s hs
lemma N5 {w:ℕ} (c t:Fin w) (hct:c≠t)
    (U:Zab Bool ℂ) (y:Bits w):
    gateMatrix (.two c t hct (mf U))*ᵥbasisColumn y=
      ∑ b:Bool,((if y c then (U:Op Bool) else 1) b (y t)) •
        ak (Zag y t b):=by
  rw [matrix_mulVec_basisColumn]
  funext x
  simp only [Zcn,Zco,smul_eq_mul,ak,eq_update_iff]
  have hrest:(∀ s,s≠t → x s=y s) ↔
      (∀ s,s≠c → s≠t → x s=y s) ∧ x c=y c:=by
    constructor
    · intro h
      exact ⟨fun s _ hs=> h s hs,h c hct⟩
    · rintro ⟨h,hc⟩ s hst
      by_cases hsc:s=c
      · simpa only [hsc] using hc
      · exact h s hsc hst
  simp only [hrest,gateMatrix,mf,controlledMatrix]
  by_cases h:∀ s,s≠c → s≠t → x s=y s
  · simp only [ne_eq] at h
    by_cases hc:x c=y c
    · simp only [h,hc,if_true,true_and]
      rw [hc]
      cases hy:y c <;> cases hx:x t <;> simp [h,hy,hx,Zbc]
    · simp [h,hc]
  · simp only [ne_eq] at h
    simp [h]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma controlledWireMatrix_column {n:ℕ} (p:Bits n → Bool) (t:Fin n)
    (U:Zab Bool ℂ) (y:Bits n):
    d_ p t U*ᵥbasisColumn y=
      ∑ b:Bool,((if p y then (U:Op Bool) else (1:Op Bool)) b (y t)) •
        ak (Zag y t b):=by
  rw [matrix_mulVec_basisColumn]
  funext x
  simp only [d_,Zcn,Zco,smul_eq_mul,ak,
    eq_update_iff]
  cases hp:p y <;> cases hx:x t <;> simp [hp,hx]
lemma FV {n w:ℕ}
    (e:Bits n ↪ Bits w) (t:Fin n) (c t':Fin w) (hct:c≠t')
    (p:Bits n → Bool) (U:Zab Bool ℂ)
    (ht:∀ y,e y t'=y t) (hc:∀ y,e y c=p y)
    (hu:∀ y b,e (Zag y t b)=Zag (e y) t' b):
    gateMatrix (.two c t' hct (mf U))*aa e=
      aa e*d_ p t U:=by
  ext x y
  have hv:gateMatrix (.two c t' hct (mf U))*ᵥ
      (aa e*ᵥbasisColumn y)=
      aa e*ᵥ(d_ p t U*ᵥbasisColumn y):=by
    rw [inclusionMatrix_mulVec_basisColumn,N5,
      controlledWireMatrix_column,Zbs]
    simp only [Zba,inclusionMatrix_mulVec_basisColumn,ht,hc,hu]
  have hx:=congrFun hv x
  simp only [matrix_mulVec_basisColumn] at hx
  simpa only [ZbH,dotProduct,Zav] using hx
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Sj {n m:ℕ} (C:BoolCircuit n m)
    (x:Bits n) (y:Bits m) (t:Fin n) (b:Bool):
    c3 C (Zag x t b) y=
      Zag (c3 C x y) (o2 C t) b:=by
  funext i
  by_cases hit:i=o2 C t
  · subst i
    simp [ue]
  · rw [Zax hit]
    by_cases hin:i.val < n
    · have hnt:(⟨i.val,hin⟩:Fin n)≠t:=by
        intro he
        apply hit
        apply Zak
        exact congrArg (fun z:Fin n=> z.val) he
      simp only [c3,dif_pos hin,Zax hnt]
    · simp only [c3,dif_neg hin]
lemma xL {a b:Type} [Fintype b] [DecidableEq b]
    (p:b ≃ b) (e f:a ↪ b) (h:∀ x,p (e x)=f x):
    (ah p:Op b)*aa e=aa f:=by
  rw [zL]
  ext i j
  simp only [ZaY,id_eq,aa,p.symm_apply_eq,h]
  split_ifs <;> rfl
lemma Vy {n m:ℕ} (C:BoolCircuit n m) (hC:C.WellFormed):
    (ah (ar (cG C hC)):
      Op (Bits (n+C.size+m)))*aa (mz C)=
      aa (oT C):=by
  apply xL
  intro x
  change ar (cG C hC)
    (c3 C x (fun _=> false))=c3 C x (C.eval x)
  rw [yR]
  simp only [ZdV]
lemma booleanControl_gate_intertwines {n:ℕ} (C:BoolCircuit n 1) (t:Fin n)
    (U:Zab Bool ℂ)
    (hC:∀ x b,C.eval (Zag x t b) 0=C.eval x 0):
    gateMatrix (.two (gV C 0) (o2 C t)
      (rE C t) (mf U))*aa (oT C)=
      aa (oT C)*d_ (fun x=> C.eval x 0) t U:=by
  apply FV
  · intro x
    exact ue C x (C.eval x) t
  · intro x
    exact zK C x (C.eval x) 0
  · intro x b
    change c3 C (Zag x t b) (C.eval (Zag x t b))=
      Zag (c3 C x (C.eval x)) (o2 C t) b
    have he:C.eval (Zag x t b)=C.eval x:=by
      funext j
      have hj:j=(0:Fin 1):=ZcR _ _
      simpa only [hj] using hC x b
    rw [he,Sj]
lemma QR {n:ℕ} (C:BoolCircuit n 1) (hC:C.WellFormed)
    (t:Fin n) (U:Zab Bool ℂ)
    (ht:∀ x b,C.eval (Zag x t b) 0=C.eval x 0):
    let P:Op (Bits (n+C.size+1)):=
      ah (ar (cG C hC))
    Pᴴ*gateMatrix (.two (gV C 0) (o2 C t)
      (rE C t) (mf U))*P*aa (mz C)=
      aa (mz C)*d_ (fun x=> C.eval x 0) t U:=by
  dsimp only
  let P:Zab (Bits (n+C.size+1)) ℂ:=
    ah (ar (cG C hC))
  have hP:(P:Op (Bits (n+C.size+1)))ᴴ*(P:Op (Bits (n+C.size+1)))=1:=P.property.1
  have hcompute:=Vy C hC
  change (P:Op (Bits (n+C.size+1)))*aa (mz C)=
    aa (oT C) at hcompute
  rw [Zad,Zad,hcompute,
    booleanControl_gate_intertwines C t U ht,← Zad,← hcompute,
    ← Zad,hP,ZaF]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma MZ {n:ℕ} (C:BoolCircuit n 1) (hC:C.WellFormed)
    (t:Fin n) (U:Zab Bool ℂ):
    circuitSize (lO C hC t U) ≤ n+61*C.size+12:=by
  have hp:=yS C hC
  have hf:=n4 (cG C hC)
  have hb:=n4 (cG C hC).reverse
  simp only [Zfh] at hb
  change n+C.size+1+(oS C hC t U).length ≤ _
  simp only [oS,ZbP,ZaD,Zbp]
  omega
lemma Ju {n:ℕ} (C:BoolCircuit n 1) (hC:C.WellFormed)
    (t:Fin n) (U:Zab Bool ℂ):
    let P:Op (Bits (n+C.size+1)):=
      ah (ar (cG C hC))
    circuitUnitary (lO C hC t U)=
      Pᴴ*gateMatrix (.two (gV C 0) (o2 C t)
        (rE C t) (mf U))*P:=by
  dsimp only
  change (oS C hC t U).foldl (fun A g=> gateMatrix g*A) 1=_
  have hf:((cG C hC).flatMap vh).foldl
      (fun A g=> gateMatrix g*A) 1=
      (ah (ar (cG C hC)):
        Op (Bits (n+C.size+1))):=nL _
  have hb:((cG C hC).reverse.flatMap vh).foldl
      (fun A g=> gateMatrix g*A) 1=
      (ah (ar (cG C hC)).symm:
        Op (Bits (n+C.size+1))):=by
    have h:=nL (cG C hC).reverse
    change _=(ah
      (ar (cG C hC).reverse):Op (Bits (n+C.size+1))) at h
    rw [x5] at h
    exact h
  unfold oS
  rw [Zde,Zde,pU,hb]
  simp only [ZcL,Zez]
  rw [hf,← ou]
  simp only [Zad]
lemma Os {n:ℕ} (C:BoolCircuit n 1) (hC:C.WellFormed)
    (t:Fin n) (U:Zab Bool ℂ) (x:Bits n):
    dN (lO C hC t U) x=mz C x:=by
  funext i
  change (if h:i.val < n then x ⟨i.val,h⟩ else false)=c3 C x (fun _=> false) i
  dsimp only [c3]
  split_ifs <;> simp_all
lemma LL {n:ℕ} (C:BoolCircuit n 1) (hC:C.WellFormed)
    (t:Fin n) (U:Zab Bool ℂ):
    inputEmbedding (lO C hC t U)=aa (mz C):=by
  ext z x
  rw [xU,Os]
  simp only [aa]
  split_ifs <;> simp_all
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma PJ {q:ℕ} (x y:Fin q → Bool):
    mZ x y=true ↔ af x=af y:=by
  rw [kR,(jV q).eq_iff]
lemma Lq {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aj (fun x (_:Unit)=> mZ (fun j=> x (a j)) (fun j=> x (b j))) (6*q+3):=by
  have h:=aam i₀ (fun x j=> !(ZaG (x (a j)) (x (b j))))
    (fun j=> hp_neg (Q0 (a j) (b j)))
  convert h using 1
  · funext x u
    congr 1
  · ring
end BooleanPrograms
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma BK {n:ℕ} (t:Fin n) (x:Bits n):
    oz t x=true ↔ ∀ j,j≠t → x j=false:=by
  rw [oz,BooleanPrograms.bool_prod_eq_true]
  constructor
  · intro h j hj
    have he:=h j (Zat _)
    simp only [if_neg hj] at he
    cases hx:x j <;> simp_all
  · intro h j hj
    by_cases he:j=t
    · simp [he]
    · simp only [if_neg he,h j he,Bool.not_false]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
variable (a:Type) [Fintype a] [DecidableEq a]
variable {a}
lemma TwoLevelFactor.aaD (f:TwoLevelFactor a) (v:a → ℂ)
    (hi:v f.first=0) (hj:v f.second=0):(f.value:Op a)*ᵥv=v:=by
  funext k
  by_cases hki:k=f.first
  · subst k
    rw [TwoLevelFactor.value,Nn,hi,hj]
    simp
  · by_cases hkj:k=f.second
    · subst k
      rw [TwoLevelFactor.value,L3,hi,hj]
      simp
    · exact Nm _ _ _ _ _ _ hki hkj
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
lemma VL {a:Type} [Fintype a] [DecidableEq a] (v:a → ℂ):
    ∑ i,v i • ak i=v:=by
  funext j
  simp [ak]
lemma UN {a:Type} [Fintype a] [DecidableEq a]
    (i j:a) (hij:i≠j) (U:Zab Bool ℂ) (c:Bool):
    (cv i j hij U:Op a)*ᵥbasisColumn (db i j hij c)=
      ∑ b:Bool,(U:Op Bool) b c • ak (db i j hij b):=by
  let E:=aa (db i j hij)
  have hE:(cv i j hij U:Op a)*E=E*(U:Op Bool):=
    unitaryExtension_intertwines E (a6 _) U
  rw [← inclusionMatrix_mulVec_basisColumn (db i j hij) c,
    Zap,hE,← Zap,matrix_mulVec_basisColumn]
  rw [← VL (fun b=> (U:Op Bool) b c),Zbs]
  simp only [E,Zba,inclusionMatrix_mulVec_basisColumn]
lemma w2 {n:ℕ} (t:Fin n):(fun _:Fin n=> false)≠gy t:=by
  intro he
  have h:=congrFun he t
  simp [gy] at h
lemma Cn {n:ℕ} (t:Fin n) (x:Bits n)
    (hx:oz t x=true) (b:Bool):
    Zag x t b=db (fun _=> false) (gy t) (w2 t) b:=by
  have hz:=(BK t x).mp hx
  funext j
  by_cases hj:j=t
  · subst j
    cases b <;> simp [db,gy]
  · cases b <;> simp [db,gy,Zax hj,hz j hj]
lemma Ii {n:ℕ} (p:Bits n → Bool) (t:Fin n)
    (U:Zab Bool ℂ) (x:Bits n) (hx:p x=false):
    d_ p t U*ᵥbasisColumn x=ak x:=by
  rw [controlledWireMatrix_column,hx]
  simp only [Zbf,if_false,Zbc]
  simp only [ite_smul,one_smul,zero_smul,ZdD,Zat,if_true]
  simp only [Zcg,Zat,if_true]
  rw [ZfT]
lemma KG {n:ℕ} (t:Fin n) (U:Zab Bool ℂ):
    d_ (oz t) t U=
      (cv (fun _=> false) (gy t) (w2 t) U:Op (Bits n)):=by
  ext z x
  have hv:d_ (oz t) t U*ᵥbasisColumn x=
      (cv (fun _=> false) (gy t) (w2 t) U:Op (Bits n))*ᵥ
        ak x:=by
    cases hx:oz t x
    · rw [Ii _ _ _ _ hx]
      symm
      apply TwoLevelFactor.aaD
        (⟨fun _=> false,gy t,w2 t,U⟩:TwoLevelFactor (Bits n))
      · simp only [ak]
        have he:(fun _:Fin n=> false)≠x:=by
          intro he
          subst x
          have hzero:oz t (fun _:Fin n=> false)=true:=
            (BK _ _).mpr (fun _ _=> rfl)
          rw [hzero] at hx
          contradiction
        exact if_neg he
      · simp only [ak]
        have he:gy t≠x:=by
          intro he
          subst x
          have hzero:oz t (gy t)=true:=by
            apply (BK _ _).mpr
            intro j hj
            simp [gy,Zax hj]
          rw [hzero] at hx
          contradiction
        exact if_neg he
    · have he:x=db (fun _=> false) (gy t) (w2 t) (x t):=by
        rw [← Cn t x hx (x t),ZfT]
      rw [controlledWireMatrix_column,hx]
      simp only [if_true]
      have H:=UN (fun _:Fin n=> false) (gy t)
        (w2 t) U (x t)
      rw [← he] at H
      rw [H]
      apply Zaj rfl
      intro b hb
      rw [Cn t x hx b]
  have h:=congrFun hv z
  simpa only [matrix_mulVec_basisColumn] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Wt {n:ℕ} (s:Finset (Fin n)):
    ∃ ops:List (eH n),ops.length ≤ s.card ∧
      ∀ (x:Bits n) i,ar ops x i=if i∈s then !(x i) else x i:=by
  induction s using Zfb with
  | empty=> exact ⟨[],by simp,by intro x i;simp [ar]⟩
  | @insert j s hjs ih=>
    obtain ⟨ops,hlen,heval⟩:=ih
    refine ⟨.bitNot j::ops,?_,?_⟩
    · simp only [ZaD,Finset.card_insert_of_notMem hjs]
      omega
    · intro x i
      rw [e7,Zbi,heval]
      change (if i∈s then !(mH j x i) else mH j x i)=_
      by_cases hij:i=j
      · subst i
        simp [hjs,mH]
      · simp [hij,mH,Zax hij]
lemma W8 {n:ℕ} (t:Fin n) (s:Finset (Fin n)) (ht:t∉s):
    ∃ ops:List (eH n),ops.length ≤ s.card ∧
      ∀ (x:Bits n) i,ar ops x i=
        if i∈s then ZaG (x t) (x i) else x i:=by
  induction s using Zfb with
  | empty=> exact ⟨[],by simp,by intro x i;simp [ar]⟩
  | @insert j s hjs ih=>
    have htj:t≠j:=fun he=> ht (by simp [he])
    have hts:t∉s:=fun h=> ht (ZeB h)
    obtain ⟨ops,hlen,heval⟩:=ih hts
    refine ⟨.bitXor t j htj::ops,?_,?_⟩
    · simp only [ZaD,Finset.card_insert_of_notMem hjs]
      omega
    · intro x i
      rw [e7,Zbi,heval]
      change (if i∈s then ZaG (iJ t j htj x t) (iJ t j htj x i)
        else iJ t j htj x i)=_
      by_cases hij:i=j
      · subst i
        simp [hjs,iJ,htj]
      · simp [hij,iJ,Zax hij,Zax htj]
lemma Tu {n:ℕ} (x y:Bits n) (hxy:x≠y):
    ∃ (t:Fin n) (ops:List (eH n)),ops.length ≤ 2*n ∧
      ar ops x=(fun _=> false) ∧
      ar ops y=gy t:=by
  obtain ⟨t,ht⟩:∃ t,x t≠y t:=by
    by_contra h
    push_neg at h
    exact hxy (funext h)
  let s:Finset (Fin n):=Finset.univ.filter (fun j=> x j=true)
  let d:Bits n:=fun j=> ZaG (x j) (y j)
  let r:Finset (Fin n):=Finset.univ.filter (fun j=> j≠t ∧ d j=true)
  have htr:t∉r:=by simp [r]
  obtain ⟨ps,adY,hp⟩:=Wt s
  obtain ⟨qs,adV,hq⟩:=W8 t r htr
  have hs:s.card ≤ n:=by
    simpa using Zby (Zfi s)
  have hr:r.card ≤ n:=by
    simpa using Zby (Zfi r)
  have hpx:ar ps x=(fun _=> false):=by
    funext j
    rw [hp]
    cases hx:x j <;> simp [s,hx]
  have hpy:ar ps y=d:=by
    funext j
    rw [hp]
    cases hx:x j <;> cases hy:y j <;> simp [s,d,hx,hy]
  have hdt:d t=true:=by
    dsimp only [d]
    cases hx:x t <;> cases hy:y t <;> simp_all
  refine ⟨t,ps++qs,by simp only [ZbP];omega,?_,?_⟩
  · rw [cQ,Zbi,hpx]
    funext j
    rw [hq]
    split_ifs <;> rfl
  · rw [cQ,Zbi,hpy]
    funext j
    rw [hq]
    by_cases hjt:j=t
    · subst j
      simp [htr,hdt,gy]
    · cases hdj:d j <;> simp [r,hjt,hdj,hdt,gy,Zax hjt]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Bg {a b:Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (P:Zab b ℂ)
    (E F:Matrix b a ℂ) (U:Op a) (hPE:(P:Op b)*E=F):
    (P:Op b)*bh E U=bh F U*(P:Op b):=by
  have hP:(P:Op b)ᴴ*(P:Op b)=1:=P.property.1
  have hFP:Fᴴ*(P:Op b)=Eᴴ:=by
    rw [← hPE,ZaN,Zad,hP,ZaO]
  unfold bh
  rw [Matrix.mul_add,Zfe,Matrix.mul_sub,Zff,ZaO,ZaF]
  congr 1
  · calc
      (P:Op b)*(E*U*Eᴴ)=((P:Op b)*E)*U*Eᴴ:=by simp only [Zad]
      _=F*U*(Fᴴ*(P:Op b)):=by rw [hPE,hFP]
      _=(F*U*Fᴴ)*(P:Op b):=by simp only [Zad]
  · congr 1
    calc
      (P:Op b)*(E*Eᴴ)=((P:Op b)*E)*Eᴴ:=by rw [Zad]
      _=F*(Fᴴ*(P:Op b)):=by rw [hPE,hFP]
      _=(F*Fᴴ)*(P:Op b):=by rw [Zad]
lemma DU {a:Type} [Fintype a] [DecidableEq a]
    (p:a ≃ a) (i j:a) (hij:i≠j) (U:Zab Bool ℂ):
    (ah p:Op a)*(cv i j hij U:Op a)=
      (cv (p i) (p j) (fun h=> hij (p.injective h)) U:Op a)*
        (ah p:Op a):=by
  apply Bg
  apply xL
  intro c
  cases c <;> rfl
lemma DV {a:Type} [Fintype a] [DecidableEq a]
    (p:a ≃ a) (i j:a) (hij:i≠j) (U:Zab Bool ℂ):
    (ah p:Op a)ᴴ*
      (cv (p i) (p j) (fun h=> hij (p.injective h)) U:Op a)*
        (ah p:Op a)=(cv i j hij U:Op a):=by
  rw [Zad,← DU,← Zad]
  have hp:(ah p:Op a)ᴴ*(ah p:Op a)=1:=
    (ah p).property.1
  rw [hp,ZaF]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma wG {a b c:Type} [Fintype b] [DecidableEq b]
    (A:Matrix a b ℂ) (e:c ↪ b):A*aa e=A.submatrix id e:=by
  ext i j
  simp [Zav,aa,ZaY]
lemma inclusion_mul_inclusion {a b c:Type} [Fintype b] [DecidableEq b] [DecidableEq a]
    (e:b ↪ a) (f:c ↪ b):aa e*aa f=aa (f.trans e):=by
  rw [wG]
  rfl
lemma liftWireMatrix_attach_intertwines {v w:ℕ} (e:Fin v ↪ Fin w)
    (e₀:aS e → Bool) (A:Op (Bits v)):
    aP e A*aa (aJ e e₀)=aa (aJ e e₀)*A:=by
  ext x y
  rw [wG]
  simp only [ZaY,id_eq,jb]
  have hs:=aR e e₀ y
  have adT:(fun i=> aJ e e₀ y (e i))=y:=congrArg ZaU hs
  have henv:(fun i:aS e=> aJ e e₀ y i.val)=e₀:=congrArg Zbb hs
  rw [adT,henv]
  have he (z:Bits v):x=aJ e e₀ z ↔
      (fun i=> x (e i))=z ∧ (fun i:aS e=> x i.val)=e₀:=by
    rw [← (aU e).injective.eq_iff,aR,ZbM]
    rfl
  simp only [Zav,aa,he,ite_mul,one_mul,zero_mul]
  by_cases hx:(fun i:aS e=> x i.val)=e₀
  · simp only [hx,and_true,if_true]
    simp
  · simp only [hx,and_false,if_false,Zbh]
lemma zR {n b c:ℕ} (C:Circuit n b) (D:Circuit n c)
    (e:Fin C.wires ↪ Fin D.wires) (e₀:aS e → Bool)
    (hs:∀ x,aU e (dN D x)=(dN C x,e₀))
    (A:Op (Bits C.wires)) (V:Op (Bits n)) (hA:A*inputEmbedding C=inputEmbedding C*V):
    aP e A*inputEmbedding D=inputEmbedding D*V:=by
  let J:=aa (aJ e e₀)
  have hE:J*inputEmbedding C=inputEmbedding D:=by
    let f:Bits n ↪ Bits C.wires:=⟨dN C,HI C⟩
    have hf:inputEmbedding C=aa f:=by
      ext x y
      rw [xU]
      simp only [aa,f,Zas]
      split_ifs <;> simp_all
    rw [hf,inclusion_mul_inclusion]
    ext z x
    rw [xU]
    have he:aJ e e₀ (dN C x)=dN D x:=by
      apply (aU e).injective
      rw [aR,hs]
    simp only [aa,Zbz,Zas,f,he]
  rw [← hE,← Zad,liftWireMatrix_attach_intertwines,Zad,hA,
    ← Zad,hE]
lemma Jy {n b c:ℕ} (C:Circuit n b) (D:Circuit n c)
    (e:Fin C.wires ↪ Fin D.wires)
    (he:∀ i:Fin n,e ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩=
      ⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩) (x:Bits n):
    aU e (dN D x)=(dN C x,fun _=> false):=by
  apply ZaA
  · funext j
    change dN D x (e j)=dN C x j
    by_cases hj:j.val < n
    · let i:Fin n:=⟨j.val,hj⟩
      have hj':j=(⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩:Fin C.wires):=Zak rfl
      rw [hj',he]
      simp only [dN,dif_pos i.isLt]
    · have hei:¬(e j).val < n:=by
        intro hi
        let i:Fin n:=⟨(e j).val,hi⟩
        have hji:j=(⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩:Fin C.wires):=by
          apply e.injective
          rw [he]
        have hv:=congrArg (fun k:Fin C.wires=> k.val) hji
        exact hj (hv ▸ i.isLt)
      simp only [dN,dif_neg hei,dif_neg hj]
  · funext j
    change dN D x j.val=false
    have hj:¬j.val.val < n:=by
      intro hi
      let i:Fin n:=⟨j.val.val,hi⟩
      apply j.property ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩
      rw [he]
    simp only [dN,dif_neg hj]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma wE {n:ℕ} (C D:Circuit n n)
    (hC:∀ i,(C.output i).val=i.val) (hD:∀ i,(D.output i).val=i.val):
    ∀ i,((b8 C D).output i).val=i.val:=by
  intro i
  have he:D.output i=(⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩:Fin D.wires):=Zak (hD i)
  change (kL C D (D.output i)).val=i.val
  rw [he,Hw]
  exact hC i
lemma composeCircuit_clean_intertwines {n:ℕ} (C D:Circuit n n)
    (hC:∀ i,(C.output i).val=i.val) (U V:Op (Bits n))
    (hU:circuitUnitary C*inputEmbedding C=inputEmbedding C*U)
    (hV:circuitUnitary D*inputEmbedding D=inputEmbedding D*V):
    circuitUnitary (b8 C D)*inputEmbedding (b8 C D)=
      inputEmbedding (b8 C D)*(V*U):=by
  let E:Matrix (Bits (C.wires+D.wires)) (Bits n) ℂ:=inputEmbedding (b8 C D)
  have hfirst:aP (lD C D) (circuitUnitary C)*
      E=E*U:=by
    apply zR C (b8 C D) (lD C D)
      (fun _=> false) _ _ _ hU
    exact Jy C (b8 C D) (lD C D) (fun i=> rfl)
  have hsecond:aP (kL C D) (circuitUnitary D)*
      E=E*V:=by
    apply zR D (b8 C D) (kL C D)
      (fun _=> false) _ _ _ hV
    apply Jy
    intro i
    apply Zak
    have hv:=congrArg (fun j:Fin (C.wires+D.wires)=> j.val) (Hw C D i)
    exact hv.trans (hC i)
  let A:Op (Bits (C.wires+D.wires)):=circuitUnitary (b8 C D)
  have hA:A=aP (kL C D) (circuitUnitary D)*
      aP (lD C D) (circuitUnitary C):=Vn C D
  change A*E=E*(V*U)
  rw [hA,Zad,hfirst,← Zad,hsecond,Zad]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma K6 {n:ℕ} (ops:List (eH n)):
    inputEmbedding (lK ops)=(1:Op (Bits n)):=
  nn _
lemma K7 {n:ℕ} (ops:List (eH n)):
    circuitUnitary (lK ops)*inputEmbedding (lK ops)=
      inputEmbedding (lK ops)*
        (ah (ar ops):Op (Bits n)):=by
  rw [K6,ZaO,ZaF,reversibleProgramCircuit_unitary]
  rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Ex {a b:Type} [Fintype a] [Fintype b]
    [DecidableEq b] (E:Matrix b a ℂ) (U:Op a):
    (bh E U)ᴴ=bh E Uᴴ:=by
  simp only [bh,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    ZaN,Zce,Zdj,
    Zad]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Xw (m:ℕ):qubits m ≤ m:=by
  apply (Nat.clog_le_iff_le_pow (by decide:1 < 2)).mpr
  exact ZaJ (show m < 2^m from Zdk)
lemma Xz (m:ℕ) (hm:1 ≤ m):2^qubits m ≤ 2*m:=by
  cases hq:qubits m with
  | zero=> simp only [pow_zero];omega
  | succ q=>
    have hlt:q < ZcS 2 m:=by change q < qubits m;omega
    have hp:2^q < m:=(Nat.lt_clog_iff_pow_lt (by decide:1 < 2)).mp hlt
    rw [pow_succ]
    omega
lemma WI (m:ℕ) (hm:2 ≤ m):0 < qubits m:=by
  by_contra h
  have hq:qubits m=0:=by omega
  have hb:=qubits_zero_dim_le_one hq
  omega
lemma exists_fourCoordinateUnitaryCircuit (m:ℕ) (hm:2 ≤ m)
    (U:Zab (Bits (4*qubits m)) ℂ):
    ∃ C:Circuit (4*qubits m) (4*qubits m),
      circuitSize C ≤ 4*m+(1068*m+195)*((2*m)^8+(2*m)^4) ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*(U:Op (Bits (4*qubits m)))) ∧
      ∀ X:Op (Bits (4*qubits m)),circuitChannel C X=
        (U:Op (Bits (4*qubits m)))*X*(U:Op (Bits (4*qubits m)))ᴴ:=by
  have hq:=WI m hm
  obtain ⟨C,yu,hout,xZ,aa7⟩:=exists_unitaryCircuit (by omega:0 < 4*qubits m) U
  refine ⟨C,?_,hout,xZ,aa7⟩
  have hdim:=Xw m
  have hp:=Xz m (by omega)
  have hpow:2^(4*qubits m) ≤ (2*m)^4:=by
    rw [Zbn 4,pow_mul]
    exact ZdY hp 4
  have acX:(2^(4*qubits m))^2 ≤ (2*m)^8:=by
    have h:=ZdY hpow 2
    simpa only [← pow_mul] using h
  apply yu.trans
  apply Zdv
  · omega
  · exact Zdf (by omega:267*(4*qubits m)+195 ≤ 1068*m+195)
      (Zdv acX hpow)
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma aad (n:ℕ) (x:HookGrid n → Bool) (c:HookGrid n):0 < pS n x c:=by
  unfold pS
  split_ifs <;> omega
lemma aat (n:ℕ) (x:HookGrid n → Bool) (c:HookGrid n):pS n x c ≤ 2*n+1:=by
  have hr:=A1 (l1 c x)
  have hc:=A1 (l2 c x)
  unfold pS
  split_ifs <;> omega
lemma gridHookWord_value {n:ℕ} (L:ℕ) (x:HookGrid n → Bool) (c:HookGrid n)
    (hL:2*n+1 < 2^L):af (sY L x c)=pS n x c:=by
  have hr:=A1 (l1 c x)
  have hc:=A1 (l2 c x)
  have hrL:g8 (l1 c x) < 2^L:=by omega
  have hcL:g8 (l2 c x) < 2^L:=by omega
  have h1L:1 < 2^L:=by omega
  by_cases hx:x c=true
  · have hw:sY L x c=r8
        (r8 (fun j:Fin L=> Zay (g8 (l1 c x)) j.val)
          (fun j:Fin L=> Zay (g8 (l2 c x)) j.val) false)
        (fun j=> Zay 1 j.val) false:=by funext j;exact if_pos hx
    rw [hw,FZ,FZ,dL hrL,dL hcL,dL h1L]
    simp only [jD,Zbf,if_false,ZbG]
    have hs:g8 (l1 c x)+g8 (l2 c x) < 2^L:=by omega
    rw [Zbj hs,Zbj (by omega)]
    simp only [pS,if_pos hx]
    omega
  · have hw:sY L x c=(fun j:Fin L=> Zay 1 j.val):=by
      funext j;exact if_neg hx
    rw [hw,dL h1L,pS,if_neg hx]
lemma ZH {n:ℕ} (c:HookGrid n):aj (l1 c) (3*n):=by
  have H (j:Fin n):aj (fun x (_:Unit)=> l1 c x j) 3:=by
    by_cases h:c.2 < j
    · convert hp_mono (hp_wire (fun _:Unit=> (c.1,j))) (by decide:0 ≤ 3) using 1
      funext x u;exact if_pos h
    · convert hp_const c false using 1
      funext x u;exact if_neg h
  simpa only [Zbn] using x8 _ H
lemma ZI {n:ℕ} (c:HookGrid n):aj (l2 c) (3*n):=by
  have H (j:Fin n):aj (fun x (_:Unit)=> l2 c x j) 3:=by
    by_cases h:c.1 < j
    · convert hp_mono (hp_wire (fun _:Unit=> (j,c.2))) (by decide:0 ≤ 3) using 1
      funext x u;exact if_pos h
    · convert hp_const c false using 1
      funext x u;exact if_neg h
  simpa only [Zbn] using x8 _ H
lemma Zq {n:ℕ} (L:ℕ) (c:HookGrid n):
    aj (fun x=> sY L x c) (t3 n L):=by
  have hr:=hp_comp (ZH c) (E3 (r:=L) c.1 (id:Fin n → Fin n))
  have hc:=hp_comp (ZI c) (E3 (r:=L) c.1 (id:Fin n → Fin n))
  have h1:=x8 (fun _:(HookGrid n → Bool)=> fun j:Fin L=> Zay 1 j.val)
    (fun j=> hp_const c (Zay 1 j.val))
  have hadd:=xk (xk hr hc (hp_const c false)) h1 (hp_const c false)
  have H (j:Fin L):=wH (hp_wire (fun _:Unit=> c))
    (hp_map hadd (fun _:Unit=> j)) (hp_const c (Zay 1 j.val))
  have h:=x8 (fun x (j:Fin L)=> sY L x c j) H
  convert h using 1
  unfold t3 vF
  ring
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open BooleanPrograms
lemma To (n:ℕ):0 < fC n:=by unfold fC;omega
lemma Qv (n:ℕ):2*n+1 < 2^fC n:=by
  have h1:2*n+1 < 2^(2*n+1):=Zdk
  have h2:2*n+1 ≤ fC n:=by unfold fC;nlinarith
  exact h1.trans_le (Zbo (by decide) h2)
lemma Pj (n:ℕ):(2*n+1)^(n*n) < 2^fC n:=by
  have hb:2*n+1 ≤ 2^(2*n+2):=by
    have h:2*n+1 < 2^(2*n+1):=Zdk
    exact h.le.trans (Zbo (by decide) (by omega))
  have hp:=ZdY hb (n*n)
  rw [← pow_mul] at hp
  apply hp.trans_lt
  apply Zcr (by decide)
  unfold fC
  nlinarith
lemma E9 {n:ℕ} (x:HookGrid n → Bool):
    af (qk x)=∏ c:HookGrid n,pS n x c:=by
  have hfactor (i:Fin (n*n)):
      af (fun j=> sK x (i,j))=pS n x (finProdFinEquiv.symm i):=
    gridHookWord_value _ _ _ (Qv n)
  have h:=Fz (sK x) (2*n+1) (by omega)
    (To n) (Pj n)
    (by intro i;rw [hfactor];exact aat _ _ _)
  rw [show qk x=tx (sK x) from rfl,h]
  simp only [hfactor]
  exact Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _=> rfl)
lemma U7 (n:ℕ) (hn:0 < n):
    aj (@qk n) (sR n):=by
  have H (z:Fin (n*n)×Fin (fC n)):=hp_map
    (Zq (fC n) (finProdFinEquiv.symm z.1)) (fun _:Unit=> z.2)
  have hfactor:=wF (@sK n) H
  have hp:=hp_comp hfactor (RQ (n*n) (fC n) (by positivity) (To n))
  convert hp using 1
  · rfl
  · simp only [ZaL,Zan]
    rfl
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma ZW {n:ℕ} (c:HookGrid n):aj (nY c) (3*(n*n)):=by
  have H (d:HookGrid n):aj (fun x (_:Unit)=> nY c x d) 3:=by
    by_cases hd:d=c
    · convert hp_const c true using 1
      funext x u
      simp [nY,hd]
    · convert hp_mono (hp_wire (fun _:Unit=> d)) (by decide:0 ≤ 3) using 1
      funext x u
      exact Zax hd _ _
  have h:=wF (nY c) H
  simpa only [ZaL,Zan,Zbn] using h
lemma Z7 {n:ℕ} (c:HookGrid n):aj (fun x (_:Unit)=> wk c x) 3:=by
  by_cases h:c.1.val=0
  · convert hp_const c true using 1
    funext x u;exact dif_pos h
  · let p:HookGrid n:=(⟨c.1.val-1,by have:=c.1.isLt;omega⟩,c.2)
    convert hp_mono (hp_wire (fun _:Unit=> p)) (by decide:0 ≤ 3) using 1
    funext x u;exact dif_neg h
lemma aan {n:ℕ} (c:HookGrid n):aj (fun x (_:Unit)=> wt c x) 3:=by
  by_cases h:c.2.val=0
  · convert hp_const c true using 1
    funext x u;exact dif_pos h
  · let p:HookGrid n:=(c.1,⟨c.2.val-1,by have:=c.2.isLt;omega⟩)
    convert hp_mono (hp_wire (fun _:Unit=> p)) (by decide:0 ≤ 3) using 1
    funext x u;exact dif_neg h
lemma hp_gridAddable {n:ℕ} (c:HookGrid n):aj (fun x (_:Unit)=> su c x) 9:=by
  have h:=hp_mul (hp_mul (hp_neg (hp_wire (fun _:Unit=> c))) (Z7 c)) (aan c)
  convert h using 1
  · funext x u
    change (((!x c)&&wk c x)&&wt c x)=
      ((!x c)*wk c x)*wt c x
    rfl
lemma Wh (n:ℕ) (hn:0 < n):
    aj (fun x=> fun z:Fin (n*n)×Fin (fC n)=> i3 x z.1 z.2)
      ((n*n*fC n)*(3*(n*n)+sR n)):=by
  have H (z:Fin (n*n)×Fin (fC n)):=hp_map
    (hp_comp (ZW (finProdFinEquiv.symm z.1)) (U7 n hn))
    (fun _:Unit=> z.2)
  have h:=wF (fun x=> fun z:Fin (n*n)×Fin (fC n)=> i3 x z.1 z.2) H
  simpa only [ZaL,Zan] using h
lemma Y3 (n:ℕ):aj (@mQ n) (9*(n*n)):=by
  have h:=x8 (fun x (c:Fin (n*n))=> mQ x c)
    (fun c=> hp_gridAddable (finProdFinEquiv.symm c))
  simpa only [Zbn] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
lemma realRotationUnitary_apply (θ:ℝ) (i j:Bool):
    (bn θ:Op Bool) i j=
      if i then (if j then (ZcV θ:ℂ) else (Zcq θ:ℂ))
      else (if j then -(Zcq θ:ℂ) else (ZcV θ:ℂ)):=by
  cases i <;> cases j <;> simp only [bn,qr,qX,
    Zbf,Bool.true_eq_false,if_false,if_true,star_neg,Zcs,map_neg,Zdi,neg_neg]
lemma Al:(bn 0:Op Bool)=1:=by
  ext i j
  cases i <;> cases j <;> simp [realRotationUnitary_apply,Zbc]
lemma T8 (θ φ:ℝ):
    (bn (θ+φ):Op Bool)=(bn θ:Op Bool)*(bn φ:Op Bool):=by
  ext i j
  cases i <;> cases j
  <;> simp [realRotationUnitary_apply,Zav,ZdX,Real.cos_add,Real.sin_add]
  <;> push_cast <;> ring
lemma J9 (θ φ:ℝ) (i j:Bool):
    ‖(bn θ:Op Bool) i j-(bn φ:Op Bool) i j‖ ≤ |θ-φ|:=by
  have hc:‖(ZcV θ:ℂ)-(ZcV φ:ℂ)‖ ≤ |θ-φ|:=by
    rw [← Zfl,Zew,ZcD]
    exact Real.abs_cos_sub_cos_le θ φ
  have hs:‖(Zcq θ:ℂ)-(Zcq φ:ℂ)‖ ≤ |θ-φ|:=by
    rw [← Zfl,Zew,ZcD]
    exact Real.abs_sin_sub_sin_le θ φ
  cases i <;> cases j
  all_goals simp only [realRotationUnitary_apply,Zbf,if_false,if_true]
  · exact hc
  · have he:-(Zcq θ:ℂ)-(-(Zcq φ:ℂ))=-((Zcq θ:ℂ)-(Zcq φ:ℂ)):=by ring
    rw [he,norm_neg]
    exact hs
  · exact hs
  · exact hc
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
lemma yP {n:ℕ} (θ:Bits n → ℝ) (x y:Bits (n+1)):
    (c5 θ:Op (Bits (n+1))) x y=
      if (fun j:Fin n=> x j.castSucc)=(fun j:Fin n=> y j.castSucc) then
        (bn (θ (fun j=> x j.castSucc)):Op Bool) (x (Zal n)) (y (Zal n)) else 0:=by
  simp only [c5,K_,ZbZ,ZaY,
    Zfm,o5,ZaQ,blockRotationUnitary,Matrix.blockDiagonal_apply]
lemma V6 {n:ℕ} (θ φ:Bits n → ℝ):
    (c5 (fun x=> θ x+φ x):Op (Bits (n+1)))=
      (c5 θ:Op (Bits (n+1)))*(c5 φ:Op (Bits (n+1))):=by
  change Zai (o5 n).symm (o5 n).symm
    (ZdE (fun x:Bits n=> (bn (θ x+φ x):Op Bool)))=
    Zai (o5 n).symm (o5 n).symm
      (ZdE (fun x:Bits n=> (bn (θ x):Op Bool))) *
    Zai (o5 n).symm (o5 n).symm
      (ZdE (fun x:Bits n=> (bn (φ x):Op Bool)))
  rw [el,← Matrix.blockDiagonal_mul]
  congr 1
  apply congrArg ZdE
  funext x
  exact T8 _ _
lemma U1 (n:ℕ):
    (c5 (fun _:Bits n=> 0):Op (Bits (n+1)))=1:=by
  change Zai _ _ (ZdE (fun _:Bits n=> (bn 0:Op Bool)))=1
  simp only [Al]
  rw [blockDiagonal_bool_identity,q1]
lemma Ms {n:ℕ} (θ φ:Bits n → ℝ) (δ:ℝ) (hδ:0 ≤ δ)
    (h:∀ x,|θ x-φ x| ≤ δ) (x y:Bits (n+1)):
    ‖(c5 θ:Op (Bits (n+1))) x y-(c5 φ:Op (Bits (n+1))) x y‖ ≤ δ:=by
  rw [yP,yP]
  split_ifs
  · exact (J9 _ _ _ _).trans (h _)
  · simpa only [sub_self,norm_zero] using hδ
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Ih {n:ℕ} (x y:Bits (n+1)):
    (fun j:Fin n=> x j.castSucc)=(fun j:Fin n=> y j.castSucc) ↔
      ∀ i,i≠Zal n → x i=y i:=by
  constructor
  · intro h i hi
    have hiv:i.val < n:=by
      have hv:=i.isLt
      by_contra hh
      apply hi
      apply Zak
      change i.val=n
      omega
    let j:Fin n:=⟨i.val,hiv⟩
    have he:j.castSucc=i:=Zak rfl
    have hj:=congrFun h j
    simpa only [he] using hj
  · intro h
    funext j
    apply h j.castSucc
    intro he
    have hv:=congrArg (fun i:Fin (n+1)=> i.val) he
    change j.val=n at hv
    have hj:=j.isLt
    omega
lemma Gf {n:ℕ} (p:Bits n → Bool) (θ:ℝ):
    d_ (fun x:Bits (n+1)=> p (fun j=> x j.castSucc)) (Zal n)
      (bn θ)=
      (c5 (fun x=> if p x then θ else 0):Op (Bits (n+1))):=by
  ext x y
  rw [yP]
  by_cases hp:(fun j:Fin n=> x j.castSucc)=(fun j:Fin n=> y j.castSucc)
  · have hr:=(Ih x y).mp hp
    have he:p (fun j=> y j.castSucc)=p (fun j=> x j.castSucc):=congrArg p hp.symm
    simp only [d_,if_pos hr,if_pos hp,he]
    by_cases hf:p (fun j=> x j.castSucc)=true
    · simp only [if_pos hf]
    · simp only [if_neg hf,Al]
  · have hr:¬∀ i,i≠Zal n → x i=y i:=fun h=> hp ((Ih x y).mpr h)
    simp only [d_,if_neg hr,if_neg hp]
lemma SL {n:ℕ} (x:Bits (n+1)):
    Zcy (fun j=> x j.castSucc) false=Zag x (Zal n) false:=by
  funext i
  refine Fin.lastCases ?_ (fun j=> ?_) i
  · simp
  · simp
lemma S4 {n b:ℕ} (F:Bits (n+1) → Bits b)
    (hF:∀ x v,F (Zag x (Zal n) v)=F x) (x:Bits (n+1)):
    F x=F (Zcy (fun j=> x j.castSucc) false):=by
  rw [SL,hF]
lemma G1 {n b:ℕ} (F:Bits (n+1) → Bits b)
    (hF:∀ x v,F (Zag x (Zal n) v)=F x) (j:Fin b) (θ:ℝ):
    d_ (fun x=> F x j) (Zal n) (bn θ)=
      (c5 (fun x:Bits n=> if F (Zcy x false) j then θ else 0):Op (Bits (n+1))):=by
  have he:(fun x=> F x j)=(fun x=> F (Zcy (fun k=> x k.castSucc) false) j):=by
    funext x
    exact congrFun (S4 F hF x) j
  rw [he]
  exact Gf (fun x:Bits n=> F (Zcy x false) j) θ
end
section
set_option maxHeartbeats 1000000
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma QA {n b s:ℕ} (F:Bits (n+1) → Bits b)
    (ZU:aj F s) (hF:∀ x v,F (Zag x (Zal n) v)=F x)
    (w:Fin b → ℝ) (j:Fin b):
    ∃ C:Circuit (n+1) (n+1),circuitSize C ≤ n+61*s+13 ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (c5 (ua F w j):Op (Bits (n+1))):=by
  obtain ⟨B,hB,yu,hval⟩:=OZ (hp_map ZU (fun _:Fin 1=> j))
  have abk:∀ x v,B.eval (Zag x (Zal n) v) 0=B.eval x 0:=by
    intro x v
    rw [hval]
    exact congrFun (hF x v) j
  let C:=lO B hB (Zal n) (bn (w j))
  have xZ:circuitUnitary C*inputEmbedding C=inputEmbedding C*
      d_ (fun x=> B.eval x 0) (Zal n) (bn (w j)):=by
    rw [Ju,LL]
    exact QR B hB (Zal n) (bn (w j)) abk
  have hp:(fun x=> B.eval x 0)=(fun x=> F x j):=by
    funext x
    rw [hval]
    rfl
  rw [hp,G1 F hF j (w j)] at xZ
  refine ⟨C,?_,fun _=> rfl,xZ⟩
  have hs:=MZ B hB (Zal n) (bn (w j))
  dsimp only [C]
  omega
lemma LB {n b s:ℕ} (F:Bits (n+1) → Bits b)
    (ZU:aj F s) (hF:∀ x v,F (Zag x (Zal n) v)=F x)
    (w:Fin b → ℝ) (js:List (Fin b)):
    ∃ C:Circuit (n+1) (n+1),circuitSize C ≤ n+1+js.length*(n+61*s+13) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (c5 (computedAngle F w js):Op (Bits (n+1))):=by
  induction js with
  | nil=>
    refine ⟨gX [],by simp [circuitSize],fun _=> rfl,?_⟩
    have he:computedAngle F w []=(fun _=> 0):=rfl
    rw [he,U1,ZaO]
    change (1:Op (Bits (n+1)))*inputEmbedding (gX [])=inputEmbedding (gX [])
    rw [ZaF]
  | cons j js ih=>
    obtain ⟨C,yu,hout,xZ⟩:=ih
    obtain ⟨D,ab3,aby,aaq⟩:=QA F ZU hF w j
    refine ⟨b8 C D,?_,wE C D hout aby,?_⟩
    · rw [wN,ZaD,Nat.succ_mul]
      omega
    · have he:computedAngle F w (j::js)=(fun x=> ua F w j x+computedAngle F w js x):=rfl
      rw [he,V6]
      exact composeCircuit_clean_intertwines C D hout _ _ xZ aaq
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
lemma OW (b m:ℕ):(kk b m).length=30+5*m:=by
  simp only [kk,ZbP,J7,
    hornerLoopProgram_length]
  change 21+2+5*m+7=30+5*m
  omega
lemma DD (p q b:ℕ):nD p q b 2=2^b:=rfl
lemma zr (p q b:ℕ):
    nD p q b 3=(2^b)^2:=by simp only [pow_two];rfl
lemma wO (x:Fin 32 → ℕ):
    bS jO x=
      Zag (Zag x 23 0) 26 ((x 22)^2):=by
  simp only [pow_two]
  rfl
lemma hornerInitProgram_safe (L b U:ℕ) (x:Fin 32 → ℕ)
    (hx:x 22=U) (hU:U ≤ 2^b) (hb:2*b+1 ≤ L):
    ArithmeticSafe L jO x:=by
  have hu:U^2 < 2^L:=by
    calc
      _ ≤ (2^b)^2:=by gcongr
      _=2^(2*b):=by rw [Zbn 2,pow_mul]
      _ < 2^L:=Zcr (by decide) (by omega)
  simp [jO,i_,ArithmeticSafe,ArithmeticInstruction.Safe,
    ArithmeticInstruction.natStep,WordOp.valid,WordOp.natValue,Zag,hx]
  simpa only [pow_two] using hu
lemma Sn (b U A:ℕ) (x:Fin 32 → ℕ)
    (hx2:x 2=2^b) (aaW:x 22=U) (aaH:x 23=A):
    bS lF x 31=min (4*U*A/2^b) (2*2^b):=by
  simp [lF,bS,i_,ArithmeticInstruction.natStep,
    WordOp.natValue,Zag,hx2,aaW,aaH]
  ring
lemma angleFinishProgram_safe (L b U A:ℕ) (x:Fin 32 → ℕ)
    (hx2:x 2=2^b) (aaW:x 22=U) (aaH:x 23=A)
    (hU:U ≤ 2^b) (hA:A ≤ 2^b) (hb:2*b+3 ≤ L):
    ArithmeticSafe L lF x:=by
  have h4:4 < 2^L:=by
    have:2^3 ≤ 2^L:=Zbo (by decide) (by omega)
    norm_num at this ⊢;omega
  have h2:2 < 2^L:=by omega
  have hprod:U*A < 2^L:=by
    calc
      _ ≤ (2^b)^2:=by nlinarith
      _=2^(2*b):=by rw [Zbn 2,pow_mul]
      _ < 2^L:=Zcr (by decide) (by omega)
  have abd:4*(U*A) < 2^L:=by
    calc
      _ ≤ 4*(2^b)^2:=by
        apply ZbD
        rw [pow_two]
        exact Zdf hU hA
      _=2^(2*b+2):=by rw [pow_add,Zbn 2 b,pow_mul];ring
      _ < 2^L:=Zcr (by decide) (by omega)
  have aah:2*2^b < 2^L:=by
    rw [← pow_succ']
    exact Zcr (by decide) (by omega)
  have hdiv:4*(U*A)/2^b < 2^L:=(ZcN _ _).trans_lt abd
  have aer:min (4*(U*A)/2^b) (2*2^b) < 2^L:=(min_le_right _ _).trans_lt aah
  simp [lF,i_,ArithmeticSafe,ArithmeticInstruction.Safe,
    ArithmeticInstruction.natStep,WordOp.valid,WordOp.natValue,Zag,hx2,aaW,aaH]
  exact ⟨h4,hprod,abd,hdiv,h2,aah,Or.inr aah⟩
lemma OV (p q b m:ℕ):
    bS (kk b m) (dm p q) 31=
      jI (c4 p q b) b m:=by
  let x:=nD p q b
  let U:=c4 p q b
  let y:=bS jO x
  let z:=bS (e4 0 m) y
  have hx2:x 2=2^b:=DD _ _ _
  have hx3:x 3=(2^b)^2:=zr _ _ _
  have aaW:x 22=U:=ER _ _ _
  have hy2:y 2=2^b:=by simp [y,wO,hx2]
  have hy3:y 3=(2^b)^2:=by simp [y,wO,hx3]
  have acJ:y 22=U:=by simp [y,wO,aaW]
  have abU:y 23=0:=by simp [y,wO]
  have aa_:y 26=U^2:=by simp [y,wO,aaW]
  have hz2:z 2=2^b:=(wI _ _ y 2 (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hy2
  have acH:z 22=U:=(wI _ _ y 22 (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans acJ
  have acG:z 23=cN U b 0 m:=
    hornerLoopProgram_result _ _ _ _ y hy2 hy3 aa_ abU
  change bS (((es b++jO)++
    e4 0 m)++lF) (dm p q) 31=_
  rw [w5,w5,w5]
  exact Sn b U _ z hz2 acH acG
lemma Rw (p q b m A:ℕ) (hq:0 < q) (hpq:p ≤ q)
    (hqA:q < 2^A):
    ArithmeticSafe (dJ A b m) (kk b m)
      (dm p q):=by
  let L:=dJ A b m
  let x:=nD p q b
  let U:=c4 p q b
  let y:=bS jO x
  let z:=bS (e4 0 m) y
  have hbL:3*b+3 ≤ L:=by dsimp only [L,dJ];norm_num;omega
  have hmL:2*m+1 ≤ L:=by dsimp only [L,dJ];norm_num;omega
  have hm:2*(0+m)+1 < 2^L:=by
    have hn:2*m+1 < 2^(2*m+1):=Zdk
    simpa only [ZbC] using hn.trans_le (Zbo (by decide) hmL)
  have hU:U ≤ 2^b:=(min_le_right _ _).trans (ZcN _ _)
  have hx2:x 2=2^b:=DD _ _ _
  have hx3:x 3=(2^b)^2:=zr _ _ _
  have aaW:x 22=U:=ER _ _ _
  have hy2:y 2=2^b:=by simp [y,wO,hx2]
  have hy3:y 3=(2^b)^2:=by simp [y,wO,hx3]
  have acJ:y 22=U:=by simp [y,wO,aaW]
  have abU:y 23=0:=by simp [y,wO]
  have aa_:y 26=U^2:=by simp [y,wO,aaW]
  have hz2:z 2=2^b:=(wI _ _ y 2 (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hy2
  have acH:z 22=U:=(wI _ _ y 22 (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans acJ
  have acG:z 23=cN U b 0 m:=
    hornerLoopProgram_result _ _ _ _ y hy2 hy3 aa_ abU
  have acd:ArithmeticSafe L (es b) (dm p q):=by
    apply ArithmeticSafe.mono _ _ _ (Mg p q b A hq hpq hqA)
    dsimp only [L,dJ]
    omega
  have hinit:ArithmeticSafe L jO x:=
    hornerInitProgram_safe L b U x aaW hU (by omega)
  have ada:ArithmeticSafe L (e4 0 m) y:=
    hornerLoopProgram_safe L 0 m b U y hy2 hy3 aa_ abU hU (by omega) hm
  have hfinish:ArithmeticSafe L lF z:=
    angleFinishProgram_safe L b U _ z hz2 acH acG hU
      (by simpa using Au U b 0 m hU) (by omega)
  have hpre:=ArithmeticSafe.append L (es b) jO
    (dm p q) acd hinit
  have hpre2:=ArithmeticSafe.append L (es b++jO)
    (e4 0 m) (dm p q) hpre
    (by rw [w5];exact ada)
  apply ArithmeticSafe.append L _ lF _ hpre2
  rw [w5,w5]
  exact hfinish
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma WW {ι:Type} (i₀:ι) {A L:ℕ} (p q:Fin A → ι):
    aj (fun x=> pw (nk L (fun i=> x (p i)))
      (nk L (fun i=> x (q i)))) (6*L+3):=by
  let lookup:Fin 32×Fin L → Sum (Fin L) (Sum (Fin L) Unit):=fun z=>
    if z.1=0 then Zaq z.2 else if z.1=1 then Zar (Zaq z.2) else Zar (Zar ())
  have h:=hp_map (xi (hp_padWord (r:=L) i₀ p)
    (xi (hp_padWord (r:=L) i₀ q) (hp_const i₀ false))) lookup
  convert h using 1
  · funext x z
    dsimp only [lookup,pw,Zbe]
    split_ifs <;> rfl
  · ring
lemma WX {ι:Type} (i₀:ι) {A:ℕ} (p q:Fin A → ι) (b m:ℕ):
    aj (fun x=> ro b m (fun i=> x (p i)) (fun i=> x (q i)))
      (fb A b m):=by
  let L:=dJ A b m
  have hL:0 < L:=by dsimp only [L,dJ];positivity
  have hrun:=Eg (R:=32) (q:=L) (0,⟨0,hL⟩) hL (kk b m)
  have h:=hp_map (hp_comp (WW (L:=L) i₀ p q) hrun) (fun j:Fin L=> ((31:Fin 32),j))
  convert h using 1
  · rfl
  · rw [OW]
    rfl
lemma T4 {A:ℕ} (b m:ℕ) (p q:Fin A → Bool)
    (hq:0 < af q) (hpq:af p ≤ af q):
    af (ro b m p q)=
      jI (c4 (af p) (af q) b) b m:=by
  let L:=dJ A b m
  let x:=pw (nk L p) (nk L q)
  have hAL:A ≤ L:=by dsimp only [L,dJ];norm_num;omega
  have hx:dC x=dm (af p) (af q):=by
    rw [SO,padWord_value _ hAL,padWord_value _ hAL]
  have hs:ArithmeticSafe L (kk b m) (dC x):=by
    rw [hx]
    exact Rw _ _ _ _ _ hq hpq (cX q)
  have he:=congrFun (Ax (kk b m) x hs) 31
  rw [hx] at he
  exact he.trans (OV _ _ _ _)
lemma T6 {A:ℕ} (b:ℕ) (p q:Fin A → Bool)
    (hq:0 < af q) (hpq:af p ≤ af q):
    |dyadicValue (b+8) (af (ro (b+8) (b+2) p q))-
      2*ZaW (Zac (((af q-af p:ℕ):ℝ)/(af q:ℝ))/
        (1+Zac ((af p:ℝ)/(af q:ℝ))))| ≤ ((2:ℝ)^b)⁻¹:=by
  rw [T4 _ _ _ _ hq hpq]
  exact (Ks _ _ _ _ hq hpq (by omega)).trans (MI b)
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma ZM (t:ℝ):ZcV (2*ZaW t)=(1-t^2)/(1+t^2):=by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  field_simp
  ring
lemma ZE (t:ℝ):Zcq (2*ZaW t)=2*t/(1+t^2):=by
  have hs:=ZbS (by positivity:(0:ℝ) ≤ 1+t^2)
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  field_simp
  have hst:=congrArg (fun x:ℝ=> t*x) hs
  nlinarith only [hst]
lemma Yp (c s:ℝ) (hc:0 ≤ c) (hcs:c^2+s^2=1):
    ZcV (2*ZaW (s/(1+c)))=c ∧
      Zcq (2*ZaW (s/(1+c)))=s:=by
  let t:=s/(1+c)
  let D:=1+c
  have hD:0 < D:=by dsimp only [D];linarith
  have htD:t*D=s:=div_mul_cancel₀ _ (ne_of_gt hD)
  have hN:0 < 1+t^2:=by positivity
  have hnorm:(1+t^2)*D=2:=by
    dsimp only [t,D]
    field_simp
    nlinarith only [hcs]
  change ZcV (2*ZaW t)=c ∧ Zcq (2*ZaW t)=s
  rw [ZM,ZE]
  constructor
  · apply (div_eq_iff (ne_of_gt hN)).mpr
    apply mul_right_cancel₀ (ne_of_gt hD)
    calc
      (1-t^2)*D=2*c:=by dsimp only [D] at *;nlinarith only [hnorm]
      _=c*(1+t^2)*D:=by rw [mul_assoc,hnorm];ring
  · apply (div_eq_iff (ne_of_gt hN)).mpr
    apply mul_right_cancel₀ (ne_of_gt hD)
    calc
      2*t*D=2*s:=by rw [mul_assoc,htD]
      _=s*(1+t^2)*D:=by rw [mul_assoc,hnorm];ring
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Xg {r:ℕ} (x:Fin r → Bool):
    (af x:ℝ)=∑ j:Fin r,if x j then (2:ℝ)^j.val else 0:=by
  induction r with
  | zero=> simp [af]
  | succ r ih=>
    rw [af,Zcw,ZfN]
    have hi:=ih (fun j=> x j.castSucc)
    simp only [Zeq,Zdx]
    rw [hi]
    cases h:x (Zal r) <;> simp [h] <;> ring
lemma Vm {n r:ℕ} (F:Bits (n+1) → Bits r) (b:ℕ) (x:Bits n):
    computedAngle F (qM b r) (ZbF id) x=
      dyadicValue b (af (F (Zcy x false))):=by
  unfold computedAngle ua
  rw [Zet,List.sum_ofFn]
  unfold dyadicValue
  rw [Xg,Zeb]
  apply Zaj rfl
  intro j hj
  dsimp only [Zbe,id_eq,qM]
  split_ifs <;> simp
lemma Ln {ι:Type} (i₀:ι) {A sp sq:ℕ}
    (p q:(ι → Bool) → Fin A → Bool) (hp:aj p sp) (hq:aj q sq) (hA:0 < A)
    (b m:ℕ):
    aj (fun x=> ro b m (p x) (q x))
      (sp+sq+fb A b m):=by
  have h:=hp_comp (xi hp hq)
    (WX (Zaq (⟨0,hA⟩:Fin A))
      (A:=A) (fun i=> Zaq i) (fun i=> Zar i) b m)
  exact h
end
section
open BooleanPrograms
lemma Fx (A b m:ℕ):
    fb A b m ≤ 10^50*(A+b+m+4)^6:=by
  let T:=A+b+m+4
  let C:ℕ:=2^21
  have hT:1 ≤ T:=by dsimp only [T];omega
  have hL:dJ A b m=C*T:=by unfold dJ;ring
  have adX:dJ A b m+1 ≤ (C+1)*T:=by rw [hL];nlinarith
  have hlen:30+5*m ≤ 30*T:=by dsimp only [T];omega
  have hcost:=Nj (dJ A b m)
  have ab9:T ≤ T^6:=le_self_pow hT (by decide)
  have aaj:1 ≤ T^6:=one_le_pow₀ hT
  calc
    fb A b m=
        6*(C*T)+3+(30+5*m)*(32*(C*T)*eZ (dJ A b m)):=by
      unfold fb
      rw [hL]
    _ ≤ 6*(C*T)+3+(30*T)*(32*(C*T)*(1000*((C+1)*T)^4)):=by
      gcongr
      exact hcost.trans (by gcongr)
    _=6*C*T+3+(30*32*C*1000*(C+1)^4)*T^6:=by ring
    _ ≤ (6*C+3+30*32*C*1000*(C+1)^4)*T^6:=by nlinarith only [ab9,aaj]
    _ ≤ 10^50*T^6:=by gcongr;norm_num [C]
lemma GB (A b:ℕ):
    fb A (b+8) (b+2) ≤ 10^56*(A+b+2)^6:=by
  have h:=Fx A (b+8) (b+2)
  have hT:A+(b+8)+(b+2)+4 ≤ 7*(A+b+2):=by omega
  calc
    _ ≤ 10^50*(A+(b+8)+(b+2)+4)^6:=h
    _ ≤ 10^50*(7*(A+b+2))^6:=by gcongr
    _ ≤ 10^56*(A+b+2)^6:=by
      rw [mul_pow,← mul_assoc]
      exact ZcB _ (by norm_num)
lemma Bp (n A b sp sq:ℕ):
    n+1+dJ A (b+8) (b+2)*
      (n+61*(sp+sq+fb A (b+8) (b+2))+13) ≤
        10^68*(n+A+b+sp+sq+2)^7:=by
  let T:=n+A+b+sp+sq+2
  have hT:1 ≤ T:=by dsimp only [T];omega
  have abv:T ≤ T^6:=le_self_pow hT (by decide)
  have abu:T ≤ T^7:=le_self_pow hT (by decide)
  have aaj:1 ≤ T^6:=one_le_pow₀ hT
  have hn:n+1 ≤ T:=by dsimp only [T];omega
  have hsp:sp+sq ≤ T:=by dsimp only [T];omega
  have hbase:A+b+2 ≤ T:=by dsimp only [T];omega
  have hL:dJ A (b+8) (b+2) ≤ 10^8*T:=by
    have ht:A+(b+8)+(b+2)+4 ≤ 7*T:=by dsimp only [T];omega
    unfold dJ
    calc
      _ ≤ (7*T)*2^21:=ZcB _ ht
      _ ≤ 10^8*T:=by ring_nf;omega
  have hc:fb A (b+8) (b+2) ≤ 10^56*T^6:=
    (GB A b).trans (by gcongr)
  have hinner:n+61*(sp+sq+fb A (b+8) (b+2))+13 ≤ 10^59*T^6:=by
    nlinarith only [hn,hsp,hc,abv,aaj]
  calc
    _ ≤ T+(10^8*T)*(10^59*T^6):=by gcongr
    _=T+10^67*T^7:=by norm_num;ring
    _ ≤ 10^68*T^7:=by nlinarith only [abu]
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
lemma Qg (p q:ℕ) (hq:0 < q) (hp:p ≤ q):
    ZcV (a1 p q)=Zac ((p:ℝ)/(q:ℝ)) ∧
      Zcq (a1 p q)=Zac (((q-p:ℕ):ℝ)/(q:ℝ)):=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  apply Yp _ _ (ZbE _)
  rw [ZbS (by positivity),ZbS (by positivity),ZcO hp]
  field_simp
  ring
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma pairRadius_natural_sqrt (p q:ℕ):
    m6 (Zac (p:ℝ):ℂ) (Zac (q:ℝ):ℂ)=Zac ((p+q:ℕ):ℝ):=by
  unfold m6
  rw [Complex.normSq_ofReal,Complex.normSq_ofReal]
  simp only [ZeS (ZbU _),Zcw]
lemma He (p q:ℕ):
    gI p q=bn (-a1 p (p+q)):=by
  by_cases h:p+q=0
  · have hp:p=0:=by omega
    have hq:q=0:=by omega
    subst p;subst q
    apply ZaC
    simp [gI,qG,m6,a1,Al]
  · have hpos:0 < p+q:=Nat.pos_of_ne_zero h
    have hr:Zac ((p+q:ℕ):ℝ) ≠ 0:=ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hpos))
    have ⟨hc,hs⟩:=Qg p (p+q) hpos (by omega)
    have hsub:p+q-p=q:=by omega
    rw [hsub] at hs
    have hc':ZcV (a1 p (p+q))=Zac (p:ℝ)/Zac ((p+q:ℕ):ℝ):=by
      rw [hc,Real.sqrt_div (ZbU _)]
    have hs':Zcq (a1 p (p+q))=Zac (q:ℝ)/Zac ((p+q:ℕ):ℝ):=by
      rw [hs,Real.sqrt_div (ZbU _)]
    have adU:m6 (Zac (p:ℝ):ℂ) (Zac (q:ℝ):ℂ) ≠ 0:=by
      rwa [pairRadius_natural_sqrt]
    unfold gI
    rw [qG,dif_neg adU]
    apply ZaC
    ext i j
    cases i <;> cases j <;>
      simp [qr,qX,
        pairRadius_natural_sqrt,realRotationUnitary_apply,Real.cos_neg,Real.sin_neg,hc',hs',
        Zcs,Zdi]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
lemma G3 {a:Type} [Fintype a] (H:a → ℕ) (mask:a → Bool) (i:a):
    dr H mask i ≤ ip H:=by
  unfold dr
  split_ifs
  · exact ZcN _ _
  · exact ZaE _
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma So {R:ℕ} (d:Fin R) (sources:List (Fin R))
    (x:Fin R → ℕ) (hd:∀ j ∈ sources,j ≠ d):
    bS (nf d sources) x d=x d+(sources.map x).sum:=by
  induction sources generalizing x with
  | nil=> simp [nf,bS]
  | cons j sources ih=>
    let y:=(mN d j).natStep x
    change bS (nf d sources) y d=_
    rw [ih y (by intro k hk;exact hd k (by simp [hk]))]
    have hm:sources.map y=sources.map x:=by
      apply List.map_congr_left
      intro k hk
      exact Zax (hd k (by simp [hk])) _ _
    rw [hm]
    have hy:y d=x d+x j:=by simp [y,mN,ArithmeticInstruction.natStep,WordOp.natValue]
    rw [hy]
    simp only [ZcE,List.sum_cons,Zdd]
lemma UD {R:ℕ} (d:Fin R) (sources:List (Fin R))
    (x:Fin R → ℕ) (B N t L:ℕ) (hN:t+sources.length ≤ N)
    (ZY:N*B < 2^L) (hx:x d ≤ t*B)
    (hs:∀ j ∈ sources,x j ≤ B) (hd:∀ j ∈ sources,j ≠ d):
    ArithmeticSafe L (nf d sources) x:=by
  induction sources generalizing x t with
  | nil=> trivial
  | cons j sources ih=>
    have hsum:x d+x j ≤ (t+1)*B:=by
      have hj:=hs j (by simp)
      nlinarith
    have hlt:x d+x j < 2^L:=hsum.trans_lt
      ((ZcB B (by simp only [ZaD] at hN;omega)).trans_lt ZY)
    change (True ∧ x d+x j < 2^L) ∧
      ArithmeticSafe L (nf d sources) ((mN d j).natStep x)
    refine ⟨⟨trivial,hlt⟩,?_⟩
    apply ih _ (t+1) (by simp only [ZaD] at hN;omega)
    · simpa [mN,ArithmeticInstruction.natStep,WordOp.natValue] using hsum
    · intro k hk
      rw [show (mN d j).natStep x k=x k from Zax (hd k (by simp [hk])) _ _]
      exact hs k (by simp [hk])
    · intro k hk;exact hd k (by simp [hk])
lemma WD (N:ℕ):(o4 N).length=N:=by
  simp [o4,nf]
lemma Zl (N L:ℕ) (hN:0 < N) (hL:0 < L):
    aj (@uh N L) (3*L):=by
  let lookup:Fin (N+1)×Fin L → Sum (Fin L) (Fin N×Fin L):=fun p=>
    ZbQ (Zaq p.2) (fun i=> Zar (i,p.2)) p.1
  have hc:aj (fun _:((Fin N×Fin L) → Bool)=> fun _:Fin L=> false) (3*L):=by
    have h:=x8 (fun _:((Fin N×Fin L) → Bool)=> fun _:Fin L=> false)
      (fun _=> hp_const ((⟨0,hN⟩:Fin N),(⟨0,hL⟩:Fin L)) false)
    simpa only [Zbn] using h
  have h:=hp_map (xi hc (hp_wire (id:Fin N×Fin L → Fin N×Fin L))) lookup
  convert h using 1
  · funext x p
    rcases p with ⟨r,j⟩
    cases r using ZbQ <;> rfl
  · omega
lemma aaw (N L:ℕ) (hN:0 < N) (hL:0 < L):
    aj (@wv N L) (qL N L):=by
  have h:=hp_map (hp_comp (Zl N L hN hL)
    (Eg (R:=N+1) (q:=L) (0,⟨0,hL⟩) hL (o4 N)))
    (fun j:Fin L=> ((0:Fin (N+1)),j))
  convert h using 1
  · rfl
  · rw [WD]
    rfl
lemma Xo {N L:ℕ} (x:(Fin N×Fin L) → Bool):
    dC (uh x)=ZbQ 0 (fun i=> af (fun j=> x (i,j))):=by
  funext r
  cases r using ZbQ with
  | zero=> exact xu L
  | succ i=> rfl
lemma Zg {N L:ℕ} (x:(Fin N×Fin L) → Bool) (B:ℕ)
    (ZY:N*B < 2^L) (hx:∀ i,af (fun j=> x (i,j)) ≤ B):
    af (wv x)=∑ i:Fin N,af (fun j=> x (i,j)):=by
  let v:Fin (N+1) → ℕ:=ZbQ 0 (fun i=> af (fun j=> x (i,j)))
  have hv:dC (uh x)=v:=Xo x
  have aav:∀ j ∈ ZbF (fun i:Fin N=> i.succ),j ≠ (0:Fin (N+1)):=by
    intro j hj
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
    exact Fin.succ_ne_zero i
  have hs:ArithmeticSafe L (o4 N) v:=by
    apply UD 0 _ v B N 0 L
    · simp
    · exact ZY
    · simp [v]
    · intro j hj
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
      exact hx i
    · exact aav
  have he:=congrFun (Ax (o4 N) (uh x)
    (by rwa [hv])) 0
  rw [hv] at he
  change af (wv x)=bS (o4 N) v 0 at he
  rw [o4,So _ _ _ aav] at he
  simp only [v,ZeR,zero_add,Zet,List.sum_ofFn,Zbe,Zeu] at he
  exact he
end BooleanPrograms
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma yt (N A:ℕ):0 < dA N A:=by unfold dA;omega
lemma Na (N A:ℕ):A ≤ dA N A:=by unfold dA;nlinarith
lemma Kw (N A:ℕ):(2^A)^N < 2^dA N A:=by
  rw [← pow_mul]
  apply Zcr (by decide)
  unfold dA
  nlinarith
lemma Pw (N A:ℕ):N*(2^A)^N < 2^dA N A:=by
  have hN:N < 2^N:=Zdk
  calc
    _ < 2^N*(2^A)^N:=Nat.mul_lt_mul_of_pos_right hN (by positivity)
    _=2^(N+A*N):=by rw [← pow_mul,← pow_add]
    _ ≤ 2^dA N A:=by
      apply Zbo (by decide)
      unfold dA
      nlinarith
lemma denominatorProductWord_value {N A:ℕ} (H:Fin N → Fin A → Bool):
    af (mL H)=ip (fun i=> af (H i)):=by
  have hwide (i:Fin N):af (fun j=> r_ H (i,j))=af (H i):=
    padWord_value _ (Na N A) (H i)
  have h:=Fz (r_ H) (2^A) (one_le_pow₀ (by decide))
    (yt N A) (Kw N A)
    (by intro i;rw [hwide];exact (cX (H i)).le)
  simpa only [mL,ip,hwide] using h
lemma Ij {N A:ℕ} (H:Fin N → Fin A → Bool) (mask:Fin N → Bool)
    (hH:∀ i,0 < af (H i)) (i:Fin N):
    af (fun j=> mg H mask (i,j))=
      dr (fun i=> af (H i)) mask i:=by
  have abV:af (nk (dA N A) (H i))=af (H i):=
    padWord_value _ (Na N A) (H i)
  by_cases hm:mask i=true
  · have hw:(fun j=> mg H mask (i,j))=r0
        (jY (mL H) (nk (dA N A) (H i))):=by
      funext j;exact if_pos hm
    have hd:0 < af (mq
        (jY (mL H) (nk (dA N A) (H i)))):=by
      rw [Aa,abV]
      exact hH i
    rw [hw,Q7 _ hd,QW,Aa,
      denominatorProductWord_value,abV,dr,if_pos hm]
  · have hw:(fun j=> mg H mask (i,j))=(fun _=> false):=by
      funext j;exact if_neg hm
    rw [hw,xu,dr,if_neg hm]
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma RR (N A:ℕ) (hN:0 < N):
    aj (fun x:kV N A → Bool=> mL (oo x))
      (l3 N A):=by
  let i₀:kV N A:=Zar ⟨0,hN⟩
  have H (z:Fin N×Fin (dA N A)):=hp_value_testBit i₀
    (fun j:Fin A=> Zaq (z.1,j)) z.2.val
  have hwide:=wF (fun x:kV N A → Bool=>
    r_ (oo x)) H
  have h:=hp_comp hwide (RQ N (dA N A) hN (yt N A))
  convert h using 1
  · rfl
  · simp only [ZaL,Zan]
    unfold l3
    ring
lemma W3 (N A:ℕ) (hN:0 < N):
    aj (fun x:kV N A → Bool=> mg (oo x) (sI x))
      (uc N A):=by
  let L:=dA N A
  let i₀:kV N A:=Zar ⟨0,hN⟩
  have hL:0 < L:=yt N A
  have aaT (z:Fin N×Fin L):aj (fun x (_:Unit)=>
      mg (oo x) (sI x) z)
      (l3 N A+3*L+mY L+7):=by
    have hD:=RR N A hN
    have hp:=hp_padWord (r:=L) i₀ (fun j:Fin A=> Zaq (z.1,j))
    have hquot:=hp_comp (xi hD hp)
      (Mx (Zaq (⟨0,hL⟩:Fin L)) hL .divide
        (Zaq:Fin L → Sum (Fin L) (Fin L)) Zar)
    have h:=wH (hp_wire (fun _:Unit=> (Zar z.1:kV N A)))
      (hp_map hquot (fun _:Unit=> z.2)) (hp_const i₀ false)
    convert h using 1
    · rfl
    · dsimp only [WordOp.cost]
      omega
  have h:=wF (fun x:kV N A → Bool=>
    mg (oo x) (sI x)) aaT
  convert h using 1
  simp only [ZaL,Zan]
  rfl
end
section
open BooleanPrograms
lemma Cw {n:ℕ} (x:HookGrid n → Bool) (c:Fin (n*n)):
    0 < af (i3 x c):=by
  rw [i3,E9]
  apply ZdT
  intro d hd
  exact aad _ _ _
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
set_option maxHeartbeats 1000000
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma OB {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] (P:Matrix b a ℂ) (Q:Matrix c b ℂ) (U:Op a):
    bh Q (bh P U)=bh (Q*P) U:=by
  unfold bh
  simp only [Matrix.mul_add,Zfe,Matrix.mul_sub,Zff,ZaO,ZaF,
    ZaN,Zad]
  abel
lemma Re {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e:a ↪ b) (i j:a) (hij:i ≠ j) (U:Zab Bool ℂ):
    ke (aa e) (a6 e) (cv i j hij U)=
      cv (e i) (e j) (fun h=> hij (e.injective h)) U:=by
  apply ZaC
  change bh (aa e)
      (bh (aa (db i j hij)) U)=_
  rw [OB,inclusion_mul_inclusion]
  have he:(db i j hij).trans e=db (e i) (e j) (fun h=> hij (e.injective h)):=by
    apply ZbT
    intro t
    cases t <;> rfl
  rw [he]
  rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma M5 {N L:ℕ} (S:Finset (Fin N)) (x:(Fin N×Fin L) → Bool) (i:Fin N):
    af (fun j=> oi S x (i,j))=if i∈S then af (fun j=> x (i,j)) else 0:=by
  by_cases h:i∈S
  · have hw:(fun j=> oi S x (i,j))=(fun j=> x (i,j)):=by funext j;exact if_pos h
    rw [hw,if_pos h]
  · have hw:(fun j=> oi S x (i,j))=(fun _=> false):=by funext j;exact if_neg h
    rw [hw,xu,if_neg h]
lemma KU {N L:ℕ} (S:Finset (Fin N)) (x:(Fin N×Fin L) → Bool) (B:ℕ)
    (ZY:N*B < 2^L) (hx:∀ i,af (fun j=> x (i,j)) ≤ B):
    af (wg S x)=∑ i ∈ S,af (fun j=> x (i,j)):=by
  have he:=Zg (oi S x) B ZY (by
    intro i
    rw [M5]
    split_ifs
    · exact hx i
    · exact ZaE _)
  simp only [M5] at he
  rw [Finset.sum_ite_mem,Finset.univ_inter] at he
  exact he
lemma YH {N L:ℕ} (S:Finset (Fin N)) (hN:0 < N) (hL:0 < L):
    aj (@oi N L S) (3*(N*L)):=by
  let i₀:Fin N×Fin L:=(⟨0,hN⟩,⟨0,hL⟩)
  have H (p:Fin N×Fin L):aj (fun x (_:Unit)=> oi S x p) 3:=by
    by_cases hp:p.1 ∈ S
    · convert hp_mono (hp_wire (fun _:Unit=> p)) (by decide:0 ≤ 3) using 1
      funext x u;exact if_pos hp
    · convert hp_const i₀ false using 1
      funext x u;exact if_neg hp
  have h:=wF (@oi N L S) H
  simpa only [ZaL,Zan,Zbn] using h
lemma UJ {N L:ℕ} (S:Finset (Fin N)) (hN:0 < N) (hL:0 < L):
    aj (@wg N L S) (tu N L):=by
  have h:=hp_comp (YH S hN hL) (aaw N L hN hL)
  convert h using 1 <;> rfl
end BooleanPrograms
end
section
open BooleanPrograms
lemma commonWeightPartialWord_value {N A:ℕ} (S:Finset (Fin N))
    (H:Fin N → Fin A → Bool) (mask:Fin N → Bool) (hH:∀ i,0 < af (H i)):
    af (q4 S H mask)=
      ∑ i ∈ S,dr (fun i=> af (H i)) mask i:=by
  have hD:ip (fun i=> af (H i)) ≤ (2^A)^N:=by
    calc
      _ ≤ ∏ _i:Fin N,2^A:=ZfW (fun i hi=> ZaE _)
        (fun i hi=> (cX (H i)).le)
      _=_:=by simp
  have h:=KU S (mg H mask) ((2^A)^N)
    (Pw N A) (by
      intro i
      rw [Ij H mask hH]
      exact (G3 _ _ _).trans hD)
  simpa only [q4,Ij H mask hH] using h
lemma Qu (N A:ℕ) (hN:0 < N) (S:Finset (Fin N)):
    aj (fun x:kV N A → Bool=>
      q4 S (oo x) (sI x)) (ub N A):=by
  have h:=hp_comp (W3 N A hN)
    (UJ S hN (yt N A))
  convert h using 1 <;> rfl
end
section
open BooleanPrograms
lemma successorPartialWeightWord_value {n:ℕ} (S:Finset (Fin (n*n))) (x:HookGrid n → Bool):
    af (s6 S x)=∑ i∈S,dH x i:=
  commonWeightPartialWord_value _ _ _ (Cw x)
lemma My (n:ℕ) (hn:0 < n) (S:Finset (Fin (n*n))):
    aj (s6 S) (kH n):=by
  have h:=hp_comp (xi (Wh n hn) (Y3 n))
    (Qu (n*n) (fC n) (by positivity) S)
  convert h using 1 <;> rfl
lemma I4 (n:ℕ) (hn:0 < n) (S:Finset (Fin (n*n))):
    aj (oy S) (kH n):=by
  have h:=hp_comp (hp_wire (finProdFinEquiv:HookGrid n → Fin (n*n)))
    (My n hn S)
  simp only [ZbC] at h
  convert h using 1 <;> rfl
lemma FR {n:ℕ} (S:Finset (Fin (n*n))) (x:Bits (n*n)):
    af (oy S x)=∑ i∈S,tn x i:=
  successorPartialWeightWord_value S (jJ x)
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Vb {w:ℕ} (g:Gate w):gateMatrix (u7 g)=(gateMatrix g)ᴴ:=by
  ext x y
  cases g with
  | one i U=>
    have he:(∀ t,t ≠ i → x t=y t) ↔ (∀ t,t ≠ i → y t=x t):=by
      constructor <;> intro h t ht <;> exact (h t ht).symm
    simp only [u7,gateMatrix,ZaH,he,ZcX]
    split_ifs <;> simp [Zcv,ZaH]
  | two i j hij U=>
    have he:(∀ t,t ≠ i → t ≠ j → x t=y t) ↔ (∀ t,t ≠ i → t ≠ j → y t=x t):=by
      constructor <;> intro h t ht ht' <;> exact (h t ht ht').symm
    simp only [u7,gateMatrix,ZaH,he,ZcX]
    split_ifs <;> simp [Zcv,ZaH]
lemma TK {w:ℕ} (gs:List (Gate w)):
    (gs.reverse.map u7).foldl (fun U g=> gateMatrix g*U) (1:Op (Bits w))=
      (gs.foldl (fun U g=> gateMatrix g*U) (1:Op (Bits w)))ᴴ:=by
  induction gs with
  | nil=> simp
  | cons g gs ih=>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,Zde,
      ZcL,Zez]
    rw [pU gs (gateMatrix g*1),ih,Vb,ZaN]
    simp only [ZaO]
lemma XS {n:ℕ} (C:Circuit n n):circuitSize (ov C)=circuitSize C:=by
  simp [circuitSize,ov]
lemma VA {n:ℕ} (C:Circuit n n):
    circuitUnitary (ov C)=(circuitUnitary C)ᴴ:=TK C.gates
lemma Xi {n:ℕ} (C:Circuit n n) (U:Zab (Bits n) ℂ)
    (h:circuitUnitary C*inputEmbedding C=inputEmbedding C*(U:Op (Bits n))):
    circuitUnitary (ov C)*inputEmbedding (ov C)=
      inputEmbedding (ov C)*(U:Op (Bits n))ᴴ:=by
  have hC:=(uu C).1
  change (circuitUnitary C)ᴴ*circuitUnitary C=1 at hC
  have hU:=U.property.2
  change (U:Op (Bits n))*(U:Op (Bits n))ᴴ=1 at hU
  have he':inputEmbedding C*(U:Op (Bits n))ᴴ=(circuitUnitary C)ᴴ*inputEmbedding C:=by
    calc
      _=(((circuitUnitary C)ᴴ*circuitUnitary C)*inputEmbedding C)*(U:Op (Bits n))ᴴ:=by
        rw [hC,ZaF]
      _=(circuitUnitary C)ᴴ*(circuitUnitary C*inputEmbedding C)*(U:Op (Bits n))ᴴ:=by
        simp only [Zad]
      _=(circuitUnitary C)ᴴ*(inputEmbedding C*(U:Op (Bits n)))*(U:Op (Bits n))ᴴ:=by rw [h]
      _=_:=by rw [Zad,Zad,hU,ZaO]
  rw [VA]
  exact he'.symm
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma wP {a b:ℕ} (U:Bits a → Zab (Bits b) ℂ)
    (x y:Bits (a+b)):
    (a3 U:Op (Bits (a+b))) x y=
      if (fun i:Fin a=> x (i.castAdd b))=(fun i:Fin a=> y (i.castAdd b)) then
        (U (fun i=> x (i.castAdd b)):Op (Bits b)) (fun j=> x (j.natAdd a)) (fun j=> y (j.natAdd a)) else 0:=by
  simp only [a3,K_,ZbZ,ZaY,
    Zfm,Zbi,cn,ZaQ,Equiv.prodComm_apply,Prod.swap,
    blockFamilyUnitary,Matrix.blockDiagonal_apply]
lemma AR {a b:ℕ} (U:Bits a → Zab (Bits b) ℂ):
    (a3 (fun x=> star (U x)):Op (Bits (a+b)))=
      (a3 U:Op (Bits (a+b)))ᴴ:=by
  change Zai _ _ (ZdE (fun x=> (U x:Op (Bits b))ᴴ))=
    (Zai _ _ (ZdE (fun x=> (U x:Op (Bits b)))))ᴴ
  rw [ZbK,Matrix.blockDiagonal_conjTranspose]
lemma D6 {a b:ℕ}
    (U V:Bits a → Zab (Bits b) ℂ) (δ:ℝ) (hδ:0 ≤ δ)
    (h:∀ z i j,‖(U z:Op (Bits b)) i j-(V z:Op (Bits b)) i j‖ ≤ δ)
    (x y:Bits (a+b)):
    ‖(a3 U:Op (Bits (a+b))) x y-
      (a3 V:Op (Bits (a+b))) x y‖ ≤ δ:=by
  rw [wP,wP]
  split_ifs
  · exact h _ _ _
  · simpa only [sub_self,norm_zero] using hδ
local instance aaY {p q r:Type} [Fintype q]:
    HMul (Matrix p q ℂ) (Matrix q r ℂ) (Matrix p r ℂ) where
  hMul A B:=fun i j=> ∑ k,A i k*B k j
lemma xD {a b:ℕ}
    (U:Bits a → Zab (Bits b) ℂ) (z:Bits a):
    ((a3 U:Matrix (Bits (a+b)) (Bits (a+b)) ℂ)*
      aa (ag z):Matrix (Bits (a+b)) (Bits b) ℂ)=
      (aa (ag z)*(U z:Matrix (Bits b) (Bits b) ℂ):
        Matrix (Bits (a+b)) (Bits b) ℂ):=by
  ext x y
  change (∑ w:Bits (a+b),(a3 U:Op (Bits (a+b))) x w*
      aa (ag z) w y)=
    ∑ w:Bits b,aa (ag z) x w*(U z:Op (Bits b)) w y
  simp only [aa]
  simp only [mul_ite,mul_one,mul_zero,Zcg,Zat,if_true]
  rw [wP,b4,b3]
  have he (w:Bits b):x=ag z w ↔
      (fun i=> x (i.castAdd b))=z ∧ (fun j=> x (j.natAdd a))=w:=by
    rw [← (cn a b).injective.eq_iff]
    simp only [ag,Zas,Zbu]
    simp only [cn,ZaQ,ZbM]
  simp only [he,ite_mul,one_mul,zero_mul]
  by_cases hx:(fun i:Fin a=> x (i.castAdd b))=z
  · simp only [hx,and_true,if_true,true_and]
    simp
  · simp only [hx,false_and,if_false,Zbh]
lemma O8 {a b:ℕ} {o:Type} (A B:Matrix o (Bits (a+b)) ℂ)
    (h:∀ z:Bits a,(A*aa (ag (b:=b) z):Matrix o (Bits b) ℂ)=
      (B*aa (ag z):Matrix o (Bits b) ℂ)):A=B:=by
  ext i x
  obtain ⟨⟨z,y⟩,rfl⟩:=(cn a b).symm.surjective x
  have he:=congrArg (fun M:Matrix o (Bits b) ℂ=> M i y) (h z)
  change (∑ w:Bits (a+b),A i w*aa (ag z) w y)=
    ∑ w:Bits (a+b),B i w*aa (ag z) w y at he
  simp only [aa] at he
  simp only [mul_ite,mul_one,mul_zero,Zcg,Zat,if_true] at he
  exact he
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma twoLevelUnitary_star {a:Type} [Fintype a] [DecidableEq a]
    (i j:a) (hij:i≠j) (U:Zab Bool ℂ):
    star (cv i j hij U)=cv i j hij (star U):=by
  apply ZaC
  change (bh (aa (db i j hij)) U)ᴴ=
    bh (aa (db i j hij)) (U:Op Bool)ᴴ
  exact Ex _ _
lemma SS (θ:ℝ):star (bn θ)=bn (-θ):=by
  apply ZaC
  ext i j
  cases i <;> cases j <;>
    simp only [ZcX,Zcv,ZaH,
      realRotationUnitary_apply,Real.cos_neg,Real.sin_neg,Zbf,if_false,if_true,
      Complex.ofReal_neg,star_neg,neg_neg,Zcs,Zdi]
lemma XR {a:Type} [Fintype a] [DecidableEq a] (U V:Zab a ℂ)
    (δ:ℝ) (h:∀ i j,‖(V:Op a) i j-(U:Op a) i j‖ ≤ δ) (i j:a):
    ‖(star V:Zab a ℂ).val i j-(star U:Zab a ℂ).val i j‖ ≤ δ:=by
  simpa only [ZcX,Zcv,ZaH,
    ← star_sub,norm_star] using h j i
lemma exists_cleanAdjointApproximation {n s:ℕ} (U:Zab (Bits n) ℂ) (δ:ℝ)
    (h:∃ (V:Zab (Bits n) ℂ) (C:Circuit n n),circuitSize C ≤ s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits n)) ∧
      ∀ i j,‖(V:Op (Bits n)) i j-(U:Op (Bits n)) i j‖ ≤ δ):
    ∃ (V:Zab (Bits n) ℂ) (C:Circuit n n),circuitSize C ≤ s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits n)) ∧
      ∀ i j,‖(V:Op (Bits n)) i j-(star U:Zab (Bits n) ℂ).val i j‖ ≤ δ:=by
  obtain ⟨V,C,yu,hout,xZ,Zu⟩:=h
  refine ⟨star V,ov C,?_,fun _=> rfl,Xi C V xZ,?_⟩
  · simpa only [XS] using yu
  · exact XR U V δ Zu
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
lemma Cc {N b:ℕ} (e:Fin N ↪ Bits b) (i j:Fin N)
    (w:Fin N → ℕ) (S:Finset (Fin N)) (hj:j∉S):
    mm e i j w S=
      qf (aa e) (a6 e)
        (star (gG i j (∑ k ∈ S,w k) (w j))):=by
  by_cases hij:i≠j
  · rw [mm,dif_pos hij,gG,dif_pos hij,
      twoLevelUnitary_star,He,SS,neg_neg]
    change _=ke (aa e) (a6 e) _
    rw [Re,Zey hj]
    simp only [ZcM]
  · simp only [mm,dif_neg hij,gG,star_one,map_one]
lemma Df {a N b:ℕ} (e:Fin N ↪ Bits b) (i:Fin N)
    (w:Bits a → Fin N → ℕ) (S:Finset (Fin N)) (js:List (Fin N)):
    (d0 e i w S js).length=js.length:=by
  induction js generalizing S with
  | nil=> rfl
  | cons j js ih=> simp only [d0,ZaD,ih]
lemma EW {a N b:ℕ} (e:Fin N ↪ Bits b) (i:Fin N)
    (w:Bits a → Fin N → ℕ) (S:Finset (Fin N)) (js:List (Fin N))
    (hjs:js.Nodup) (aaP:∀ j∈js,j∉S):
    (d0 e i w S js).prod=
      a3 (fun z=>
        qf (aa e) (a6 e)
          (star (eW i (w z) (∑ k ∈ S,w z k) js).prod)):=by
  induction js generalizing S with
  | nil=>
    apply ZaC
    simp only [d0,ZbN,eW,star_one,map_one]
    exact (sn a b).symm
  | cons j js ih=>
    have hnodup:=List.nodup_cons.mp hjs
    have hj:=aaP j (by simp)
    have htail:∀ k∈js,k∉insert j S:=by
      intro k hk hh
      rcases Finset.mem_insert.mp hh with he|he
      · exact hnodup.1 (he ▸ hk)
      · exact aaP k (by simp [hk]) he
    rw [d0,Zcc,ih (insert j S) hnodup.2 htail]
    change o0 a b _*o0 a b _=
      o0 a b _
    rw [← map_mul]
    congr 1
    funext z
    simp only [Pi.mul_apply]
    rw [Cc e i j (w z) S hj,
      eW,Zdm,ZeF,star_mul,map_mul]
    congr 2
    congr 2
    rw [Zey hj,ZcM]
lemma EX {a N b:ℕ} (e:Fin N ↪ Bits b) (i:Fin N)
    (w:Bits a → Fin N → ℕ):
    (d0 e i w {i} (gU i)).prod=
      a3 (fun z=> qf (aa e)
        (a6 e) (jC i (w z))):=by
  have h:=EW e i w {i} (gU i)
    (Finset.univ.erase i).nodup_toList (by
      intro j hj
      simpa only [Zfq] using (show j≠i by simpa only [gU,Finset.mem_toList,
        Zdo,Zat,and_true] using hj))
  simpa only [Finset.sum_singleton,jC] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma yp (a b:ℕ) (x:Bits (a+(b+1))):
    cn a b (fun j:Fin (a+b)=> x j.castSucc)=
      ((fun i:Fin a=> x (i.castAdd (b+1))),
       (fun j:Fin b=> x (j.castSucc.natAdd a))):=by
  apply ZaA <;> funext i <;> change x _=x _ <;> congr 1 <;> apply Zak <;> rfl
lemma prefix_controls_eq_iff (a b:ℕ) (x y:Bits (a+(b+1))):
    (fun j:Fin (a+b)=> x j.castSucc)=(fun j:Fin (a+b)=> y j.castSucc) ↔
      (fun i:Fin a=> x (i.castAdd (b+1)))=(fun i:Fin a=> y (i.castAdd (b+1))) ∧
      (fun j:Fin b=> x (j.castSucc.natAdd a))=(fun j:Fin b=> y (j.castSucc.natAdd a)):=by
  constructor
  · intro h
    have he:=congrArg (cn a b) h
    rwa [yp,yp,ZbM] at he
  · rintro ⟨hp,hl⟩
    apply (cn a b).injective
    rw [yp,yp]
    exact ZaA hp hl
lemma ES {a b:ℕ} (θ:Bits a → Bits b → ℝ):
    (a3 (fun z=> c5 (θ z)):Op (Bits (a+(b+1))))=
      (c5 (vc θ):Op (Bits (a+(b+1)))):=by
  ext x y
  simp only [wP,yP,
    prefix_controls_eq_iff a b x y]
  have hx:=yp a b x
  have hp:=congrArg ZaU hx
  have hl:=congrArg Zbb hx
  change (fun i:Fin a=> x (i.castAdd b).castSucc)=(fun i=> x (i.castAdd (b+1))) at hp
  change (fun j:Fin b=> x (j.natAdd a).castSucc)=(fun j=> x (j.castSucc.natAdd a)) at hl
  have htx:(Zal b).natAdd a=Zal (a+b):=Zak rfl
  simp only [vc,hp,hl,htx]
  split_ifs <;> simp_all
lemma Ze {b:ℕ} (x:Bits (b+1)):
    oz (Zal b) x=true ↔ (fun j:Fin b=> x j.castSucc)=(fun _=> false):=by
  rw [BK]
  exact (Ih x (fun _=> false)).symm
lemma Ub {b:ℕ} (θ:ℝ):
    (c5 (fun x:Bits b=> if BooleanPrograms.bitsEqual x (fun _=> false) then θ else 0):
      Op (Bits (b+1)))=
      (cv (fun _=> false) (gy (Zal b)) (w2 (Zal b))
        (bn θ):Op (Bits (b+1))):=by
  rw [← Gf]
  have he:(fun x:Bits (b+1)=> BooleanPrograms.bitsEqual (fun j=> x j.castSucc) (fun _=> false))=
      oz (Zal b):=by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [BooleanPrograms.bitsEqual_correct,Ze]
  rw [he,KG]
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Um {n A sp sq:ℕ} (p q:Bits n → Bits A)
    (hp:aj p sp) (hq:aj q sq) (hA:0 < A) (b:ℕ):
    aj (kn p q b) (sp+sq+fb A (b+8) (b+2)):=by
  let p':Bits (n+1) → Bits A:=fun x=> p (fun j=> x j.castSucc)
  let q':Bits (n+1) → Bits A:=fun x=> q (fun j=> x j.castSucc)
  have hp':aj p' sp:=by
    simpa only [p',ZbR,ZbC] using hp_comp (hp_wire (Fin.castSucc:Fin n → Fin (n+1))) hp
  have hq':aj q' sq:=by
    simpa only [q',ZbR,ZbC] using hp_comp (hp_wire (Fin.castSucc:Fin n → Fin (n+1))) hq
  exact Ln (Zal n) p' q' hp' hq' hA (b+8) (b+2)
lemma D7 {n A:ℕ} (p q:Bits n → Bits A) (b:ℕ)
    (x:Bits (n+1)) (v:Bool):
    kn p q b (Zag x (Zal n) v)=kn p q b x:=by
  have he:(fun j:Fin n=> Zag x (Zal n) v j.castSucc)=(fun j=> x j.castSucc):=by
    funext j
    exact Zax (ZfX j) _ _
  unfold kn
  rw [he]
lemma IS {n A:ℕ} (p q:Bits n → Bits A)
    (hvalid:∀ x,0 < af (q x) ∧ af (p x) ≤ af (q x)) (b:ℕ) (x:Bits n):
    |computedAngle (kn p q b) (qM (b+8) _) (ZbF id) x-
      a1 (af (p x)) (af (q x))| ≤ ((2:ℝ)^b)⁻¹:=by
  rw [Vm]
  have he:(fun j:Fin n=> (Zcy x false:Bits (n+1)) j.castSucc)=x:=by
    funext j;simp only [Zep]
  unfold kn
  rw [he]
  exact T6 b (p x) (q x) (hvalid x).1 (hvalid x).2
lemma Jn {n A sp sq:ℕ} (p q:Bits n → Bits A)
    (hp:aj p sp) (hq:aj q sq) (hA:0 < A)
    (hvalid:∀ x,0 < af (q x) ∧ af (p x) ≤ af (q x)) (b:ℕ):
    ∃ (V:Zab (Bits (n+1)) ℂ) (C:Circuit (n+1) (n+1)),
      circuitSize C ≤ 10^68*(n+A+b+sp+sq+2)^7 ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (n+1))) ∧
      ∀ x y,‖(V:Op (Bits (n+1))) x y-
        (c5 (fun z=> a1 (af (p z))
          (af (q z))):Op (Bits (n+1))) x y‖ ≤ ((2:ℝ)^b)⁻¹:=by
  let F:=kn p q b
  let θ:=computedAngle F (qM (b+8) _) (ZbF id)
  obtain ⟨C,yu,hout,xZ⟩:=LB F
    (Um p q hp hq hA b) (D7 p q b)
    (qM (b+8) _) (ZbF id)
  refine ⟨c5 θ,C,?_,hout,xZ,?_⟩
  · apply yu.trans
    simp only [ZdW]
    exact Bp n A b sp sq
  · exact Ms θ _ _ (by positivity) (IS p q hvalid b)
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma hp_bitsEqual_const {ι:Type} (i₀:ι) {q:ℕ} (a:Fin q → ι) (b:Fin q → Bool):
    aj (fun x (_:Unit)=> mZ (fun j=> x (a j)) b) (2*q+3):=by
  have H (j:Fin q):aj (fun x (_:Unit)=> Bool.not (ZaG (x (a j)) (b j))) 1:=by
    cases hb:b j
    · convert hp_neg (hp_wire (fun _:Unit=> a j)) using 1
      funext x u
      simp only [hb,Zbe,ZdV]
    · convert hp_mono (hp_wire (fun _:Unit=> a j)) (by decide:0 ≤ 1) using 1
      funext x u
      dsimp only [Zbe]
      cases x (a j) <;> rfl
  have h:=aam i₀ (fun x j=> Bool.not (ZaG (x (a j)) (b j))) H
  convert h using 1
  · rfl
  · ring
end BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma BN {A:ℕ} (q:Fin A → Bool):vn q=true ↔ af q=0:=by
  rw [vn,PJ,xu]
lemma Br {A:ℕ} (q:Fin A → Bool) (hA:0 < A):
    af (fq q)=if af q=0 then 1 else af q:=by
  by_cases h:vn q=true
  · have hw:fq q=(fun j:Fin A=> Zay 1 j.val):=by funext j;exact if_pos h
    rw [hw,dL (ZeQ hA.ne'),if_pos ((BN q).mp h)]
  · have hw:fq q=q:=by funext j;exact if_neg h
    rw [hw,if_neg (fun hh=> h ((BN q).mpr hh))]
lemma A2 {A:ℕ} (p q:Fin A → Bool) (hA:0 < A):
    af (fY p q)=if af q=0 then 1 else min (af p) (af q):=by
  by_cases h:vn q=true
  · have hw:fY p q=(fun j:Fin A=> Zay 1 j.val):=by funext j;exact if_pos h
    rw [hw,dL (ZeQ hA.ne'),if_pos ((BN q).mp h)]
  · have hw:fY p q=sX p q:=by funext j;exact if_neg h
    rw [hw,NU,if_neg (fun hh=> h ((BN q).mpr hh))]
lemma completedProbabilityWord_valid {A:ℕ} (p q:Fin A → Bool) (hA:0 < A):
    0 < af (fq q) ∧
      af (fY p q) ≤ af (fq q):=by
  rw [Br q hA,A2 p q hA]
  split_ifs <;> omega
lemma LG {A:ℕ} (p q:Fin A → Bool) (hA:0 < A)
    (hpq:af p ≤ af q):
    a1 (af (fY p q))
      (af (fq q))=a1 (af p) (af q):=by
  rw [Br q hA,A2 p q hA]
  by_cases hz:af q=0
  · have hpz:af p=0:=by omega
    simp [hz,hpz,a1]
  · simp [hz,min_eq_left hpq]
lemma Qs {ι:Type} (i₀:ι) {A:ℕ} (q:Fin A → ι):
    aj (fun x=> fq (fun j=> x (q j))) (A*(2*A+10)):=by
  have hz:=hp_bitsEqual_const i₀ q (fun _=> false)
  have H (j:Fin A):=wH hz (hp_const i₀ (Zay 1 j.val))
    (hp_wire (fun _:Unit=> q j))
  convert x8 (fun x (j:Fin A)=> fq (fun i=> x (q i)) j) H using 1 <;> ring
lemma Pf {ι:Type} (i₀:ι) {A:ℕ} (p q:Fin A → ι):
    aj (fun x=> fY (fun j=> x (p j)) (fun j=> x (q j)))
      (A*(2*A+10+A*(11*A+7))):=by
  have hz:=hp_bitsEqual_const i₀ q (fun _=> false)
  have hm:=YK i₀ p q
  have H (j:Fin A):=wH hz (hp_const i₀ (Zay 1 j.val))
    (hp_map hm (fun _:Unit=> j))
  convert x8 (fun x (j:Fin A)=> fY (fun i=> x (p i)) (fun i=> x (q i)) j) H using 1 <;> ring
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
lemma Ef {ι:Type} {A sp sq:ℕ}
    (p q:(ι → Bool) → Fin A → Bool) (hp:aj p sp) (hq:aj q sq) (hA:0 < A):
    aj (fun x=> fY (p x) (q x)) (oO A sp sq):=by
  have h:=hp_comp (xi hp hq)
    (Pf (Zaq (⟨0,hA⟩:Fin A))
      (Zaq:Fin A → Sum (Fin A) (Fin A)) Zar)
  convert h using 1 <;> rfl
lemma E1 {ι:Type} {A sq:ℕ}
    (q:(ι → Bool) → Fin A → Bool) (hq:aj q sq) (hA:0 < A):
    aj (fun x=> fq (q x)) (om A sq):=by
  have h:=hp_comp hq (Qs (⟨0,hA⟩:Fin A) (id:Fin A → Fin A))
  convert h using 1 <;> rfl
lemma AF {n A sp sq:ℕ} (p q:Bits n → Bits A)
    (hp:aj p sp) (hq:aj q sq) (hA:0 < A)
    (hvalid:∀ x,af (p x) ≤ af (q x)) (b:ℕ):
    ∃ (V:Zab (Bits (n+1)) ℂ) (C:Circuit (n+1) (n+1)),
      circuitSize C ≤ 10^68*(n+A+b+oO A sp sq+om A sq+2)^7 ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (n+1))) ∧
      ∀ x y,‖(V:Op (Bits (n+1))) x y-
        (c5 (fun z=> a1 (af (p z))
          (af (q z))):Op (Bits (n+1))) x y‖ ≤ ((2:ℝ)^b)⁻¹:=by
  let p':=fun x=> fY (p x) (q x)
  let q':=fun x=> fq (q x)
  obtain ⟨V,C,yu,hout,xZ,Lr⟩:=Jn p' q'
    (Ef p q hp hq hA)
    (E1 q hq hA) hA
    (fun x=> completedProbabilityWord_valid (p x) (q x) hA) b
  refine ⟨V,C,yu,hout,xZ,?_⟩
  have he:(fun z=> a1 (af (p' z)) (af (q' z)))=
      (fun z=> a1 (af (p z)) (af (q z))):=by
    funext z
    exact LG (p z) (q z) hA (hvalid z)
  rwa [he] at Lr
lemma QU {A:ℕ} (c:Bool) (p q:Fin A → Bool):
    af (vA c p q)=if c then af p else af q:=by
  cases c <;> rfl
lemma RN {ι:Type} {A sc sp sq:ℕ}
    (c:(ι → Bool) → Bool) (p q:(ι → Bool) → Fin A → Bool)
    (hc:aj (fun x (_:Unit)=> c x) sc) (hp:aj p sp) (hq:aj q sq):
    aj (fun x=> vA (c x) (p x) (q x)) (A*(sc+sp+sq+4)):=by
  have H (j:Fin A):=wH hc (hp_map hp (fun _:Unit=> j)) (hp_map hq (fun _:Unit=> j))
  exact x8 _ H
lemma Mk (q:ℕ):a1 q q=0:=by
  simp [a1]
lemma Bb {n A sc sp sq:ℕ}
    (active:Bits n → Bool) (p q:Bits n → Bits A)
    (hc:aj (fun x (_:Unit)=> active x) sc) (hp:aj p sp) (hq:aj q sq)
    (hA:0 < A) (hvalid:∀ x,af (p x) ≤ af (q x)) (b:ℕ):
    ∃ (V:Zab (Bits (n+1)) ℂ) (C:Circuit (n+1) (n+1)),
      circuitSize C ≤ 10^68*(n+A+b+oO A (A*(sc+sp+sq+4)) sq+
        om A sq+2)^7 ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (n+1))) ∧
      ∀ x y,‖(V:Op (Bits (n+1))) x y-
        (c5 (fun z=> if active z then a1 (af (p z))
          (af (q z)) else 0):Op (Bits (n+1))) x y‖ ≤ ((2:ℝ)^b)⁻¹:=by
  let p':=fun x=> vA (active x) (p x) (q x)
  have aa6:∀ x,af (p' x) ≤ af (q x):=by
    intro x
    rw [QU]
    split_ifs
    · exact hvalid x
    · exact le_rfl
  obtain ⟨V,C,yu,hout,xZ,Lr⟩:=AF p' q
    (RN active p q hc hp hq) hq hA aa6 b
  refine ⟨V,C,yu,hout,xZ,?_⟩
  have he:(fun z=> a1 (af (p' z)) (af (q z)))=
      (fun z=> if active z then a1 (af (p z)) (af (q z)) else 0):=by
    funext z
    rw [QU]
    cases ha:active z
    · change a1 (af (q z)) (af (q z))=0
      exact Mk _
    · rfl
  rwa [he] at Lr
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma G4 {a b A sp sq:ℕ} (ha:0 < a)
    (p q:Bits a → Bits A) (hp:aj p sp) (hq:aj q sq)
    (hA:0 < A) (hvalid:∀ z,af (p z) ≤ af (q z)) (r:ℕ):
    ∃ (V:Zab (Bits (a+(b+1))) ℂ) (C:Circuit (a+(b+1)) (a+(b+1))),
      circuitSize C ≤ tj a b A sp sq r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a+(b+1)))) ∧
      ∀ x y,‖(V:Op (Bits (a+(b+1)))) x y-
        (a3 (fun z:Bits a=>
          cv (fun _=> false) (gy (Zal b)) (w2 (Zal b))
            (bn (a1 (af (p z)) (af (q z))))):
          Op (Bits (a+(b+1)))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  let pre:Bits (a+b) → Bits a:=fun x i=> x (i.castAdd b)
  let active:Bits (a+b) → Bool:=fun x=> mZ (fun j:Fin b=> x (j.natAdd a)) (fun _=> false)
  have hp':aj (fun x=> p (pre x)) sp:=by
    simpa only [ZbC,pre,ZbR] using hp_comp (hp_wire (fun i:Fin a=> i.castAdd b)) hp
  have hq':aj (fun x=> q (pre x)) sq:=by
    simpa only [ZbC,pre,ZbR] using hp_comp (hp_wire (fun i:Fin a=> i.castAdd b)) hq
  have hc:aj (fun x (_:Unit)=> active x) (2*b+3):=
    hp_bitsEqual_const ((⟨0,ha⟩:Fin a).castAdd b) (fun j:Fin b=> j.natAdd a) (fun _=> false)
  obtain ⟨V,C,yu,hout,xZ,Lr⟩:=Bb active
    (fun x=> p (pre x)) (fun x=> q (pre x)) hc hp' hq' hA (fun x=> hvalid (pre x)) r
  refine ⟨V,C,yu,hout,xZ,?_⟩
  have he:(a3 (fun z:Bits a=>
      cv (fun _=> false) (gy (Zal b)) (w2 (Zal b))
        (bn (a1 (af (p z)) (af (q z))))):
      Op (Bits (a+(b+1))))=
      (c5 (fun z:Bits (a+b)=> if active z then
        a1 (af (p (pre z))) (af (q (pre z))) else 0):
        Op (Bits (a+(b+1)))):=by
    have hf:(fun z:Bits a=> cv (fun _=> false) (gy (Zal b))
        (w2 (Zal b))
        (bn (a1 (af (p z)) (af (q z)))))=
        (fun z:Bits a=> c5 (fun x:Bits b=> if mZ x (fun _=> false) then
          a1 (af (p z)) (af (q z)) else 0)):=by
      funext z
      apply ZaC
      exact (Ub _).symm
    rw [hf,ES]
    rfl
  intro x y
  rw [he]
  exact Lr x y
end
section
lemma V7 {w v:ℕ} (e:Fin w ↪ Fin v) (op:eH w):
    bX (jj e op)=fT e (bX op):=by
  apply ZcU
  intro x
  funext i
  by_cases hi:∃ j,e j=i
  · obtain ⟨j,rfl⟩:=hi
    rw [mI]
    cases op <;> simp [jj,bX,mH,iJ,o3,
      Zag,e.injective.eq_iff]
  · have hn:∀ j,e j≠i:=by simpa only [not_exists] using hi
    rw [nW e _ x ⟨i,hn⟩]
    cases op with
    | bitNot t=>
      have ht:i≠e t:=Zbg (hn t)
      simp [jj,bX,mH,Zag,ht]
    | bitXor a t h=>
      have ht:i≠e t:=Zbg (hn t)
      simp [jj,bX,iJ,Zag,ht]
    | bitAndXor a b t ha hb=>
      have ht:i≠e t:=Zbg (hn t)
      simp [jj,bX,o3,Zag,ht]
lemma XD {w v:ℕ} (e:Fin w ↪ Fin v) (p q:Bits w ≃ Bits w):
    fT e (p.trans q)=(fT e p).trans (fT e q):=by
  apply ZcU
  intro x
  apply (aU e).injective
  simp only [Zbi,gN]
lemma X9 {w v:ℕ} (e:Fin w ↪ Fin v):
    fT e (ZaB _)=ZaB _:=by
  apply ZcU
  intro x
  apply (aU e).injective
  simp only [gN,ZdU]
lemma yG {w v:ℕ} (e:Fin w ↪ Fin v) (ops:List (eH w)):
    ar (ops.map (jj e))=fT e (ar ops):=by
  induction ops with
  | nil=> exact (X9 e).symm
  | cons op ops ih=>
    rw [ZcE,e7,e7,
      ih,V7,XD]
lemma yy {w v:ℕ} (e:Fin w ↪ Fin v)
    (ops:List (eH w)) (x:Bits v) (i:Fin w):
    ar (ops.map (jj e)) x (e i)=
      ar ops (fun j=> x (e j)) i:=by
  rw [yG,mI]
lemma yh {w v:ℕ} (e:Fin w ↪ Fin v)
    (ops:List (eH w)) (x:Bits v) (i:Fin v) (hi:∀ j,e j≠i):
    ar (ops.map (jj e)) x i=x i:=by
  rw [yG]
  exact nW e _ x ⟨i,hi⟩
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma zO (a:ℕ) {b:ℕ} (p:Bits b ≃ Bits b) (x:Bits (a+b)):
    (fun i:Fin a=> d7 a p x (i.castAdd b))=(fun i:Fin a=> x (i.castAdd b)):=by
  exact congrArg ZaU ((cn a b).apply_symm_apply ((fun i:Fin a=> x (i.castAdd b)),p (fun j:Fin b=> x (j.natAdd a))))
lemma zN (a:ℕ) {b:ℕ} (p:Bits b ≃ Bits b) (x:Bits (a+b)):
    (fun j:Fin b=> d7 a p x (j.natAdd a))=p (fun j:Fin b=> x (j.natAdd a)):=by
  exact congrArg Zbb ((cn a b).apply_symm_apply ((fun i:Fin a=> x (i.castAdd b)),p (fun j:Fin b=> x (j.natAdd a))))
lemma WO (a b:ℕ) (p:Bits b ≃ Bits b):
    fT (ig a b) p=d7 a p:=by
  apply ZcU
  intro x
  apply (cn a b).injective
  apply ZaA
  · funext i
    have hi:∀ j:Fin b,ig a b j≠i.castAdd b:=by
      intro j h
      have he:=congrArg ZaV h
      change a+j.val=i.val at he
      omega
    change fT (ig a b) p x (i.castAdd b)=d7 a p x (i.castAdd b)
    rw [nW (ig a b) p x ⟨i.castAdd b,hi⟩]
    exact (congrFun (zO a p x) i).symm
  · change (fun j:Fin b=> fT (ig a b) p x (j.natAdd a))=
      (fun j:Fin b=> d7 a p x (j.natAdd a))
    rw [zN]
    funext j
    exact mI (ig a b) p x j
lemma registerSuffixPermutation_unitary (a:ℕ) {b:ℕ} (p:Bits b ≃ Bits b):
    (a3 (fun _:Bits a=> ah p):Op (Bits (a+b)))=
      (ah (d7 a p):Op (Bits (a+b))):=by
  ext x y
  simp only [wP,eo]
  have he:x=d7 a p y ↔
      (fun i:Fin a=> x (i.castAdd b))=(fun i:Fin a=> y (i.castAdd b)) ∧
      (fun j:Fin b=> x (j.natAdd a))=p (fun j:Fin b=> y (j.natAdd a)):=by
    rw [← (cn a b).injective.eq_iff]
    change cn a b x=cn a b (d7 a p y) ↔ _
    have hp:=zO a p y
    have hs:=zN a p y
    change ((fun i:Fin a=> x (i.castAdd b)),(fun j:Fin b=> x (j.natAdd a)))=
      ((fun i:Fin a=> d7 a p y (i.castAdd b)),(fun j:Fin b=> d7 a p y (j.natAdd a))) ↔ _
    simp only [hp,hs,ZbM]
  simp only [he,ite_and]
lemma CH (a:ℕ) {b:ℕ} (ops:List (eH b)):
    ∃ C:Circuit (a+b) (a+b),circuitSize C ≤ a+b+5*ops.length ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (a3 (fun _:Bits a=> ah (ar ops)):Op (Bits (a+b))):=by
  let ops':=ops.map (jj (ig a b))
  refine ⟨lK ops',?_,fun _=> rfl,?_⟩
  · simpa only [ops',ZcQ] using reversibleProgramCircuit_size ops'
  · rw [registerSuffixPermutation_unitary]
    have h:=K7 ops'
    simp only [ops',yG,WO] at h
    exact h
end
section
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma LC {n:ℕ} (x y:Bits n) (hxy:x ≠ y) (target:Fin n):
    ∃ ops:List (eH n),ops.length ≤ 2*n+3 ∧
      ar ops x=(fun _=> false) ∧
      ar ops y=gy target:=by
  obtain ⟨t,ops,hlen,hx,hy⟩:=Tu x y hxy
  by_cases ht:t=target
  · subst t
    exact ⟨ops,by omega,hx,hy⟩
  · refine ⟨ops++vX t target ht,?_,?_,?_⟩
    · simp only [ZbP,vX,ZaD,Zbp]
      omega
    · rw [cQ,Zbi,hx,ug]
    · rw [cQ,Zbi,hy,ug]
      funext k
      by_cases hkt:k=t
      · subst k
        rw [ZdG]
        simp [gy,ht,Zbg ht]
      · by_cases adG:k=target
        · subst k
          rw [Zec]
          simp [gy]
        · rw [ZcY hkt adG]
          simp [gy,hkt,adG]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
lemma Dr {a b A sp sq:ℕ} (ha:0 < a)
    (x y:Bits (b+1)) (hxy:x≠y) (p q:Bits a → Bits A)
    (hp:aj p sp) (hq:aj q sq) (hA:0 < A)
    (hvalid:∀ z,af (p z) ≤ af (q z)) (r:ℕ):
    ∃ (V:Zab (Bits (a+(b+1))) ℂ) (C:Circuit (a+(b+1)) (a+(b+1))),
      circuitSize C ≤ gk a b A sp sq r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a+(b+1)))) ∧
      ∀ u v,‖(V:Op (Bits (a+(b+1)))) u v-
        (a3 (fun z:Bits a=> cv x y hxy
          (bn (a1 (af (p z)) (af (q z))))):
          Op (Bits (a+(b+1)))) u v‖ ≤ ((2:ℝ)^r)⁻¹:=by
  obtain ⟨ops,hlen,hx,hy⟩:=LC x y hxy (Zal b)
  let e:=ar ops
  let B:=ah e
  let P:=a3 (fun _:Bits a=> B)
  let Z:=a3 (fun z:Bits a=>
    cv (fun _=> false) (gy (Zal b)) (w2 (Zal b))
      (bn (a1 (af (p z)) (af (q z)))))
  let T:=a3 (fun z:Bits a=> cv x y hxy
    (bn (a1 (af (p z)) (af (q z)))))
  obtain ⟨V,C,yu,hout,xZ,Zu⟩:=G4 ha p q hp hq hA hvalid r
  obtain ⟨Cp,adA,ab_,abx⟩:=CH a ops
  obtain ⟨Cq,ab8,acS,aaK⟩:=CH a ops.reverse
  have acR:circuitUnitary Cq*inputEmbedding Cq=inputEmbedding Cq*(P:Op (Bits (a+(b+1))))ᴴ:=by
    have he:(fun _:Bits a=> ah (ar ops.reverse))=
        (fun _:Bits a=> star B):=by
      funext z
      apply ZaC
      rw [x5,← ou]
      rfl
    rw [he,AR] at aaK
    exact aaK
  have hp:circuitUnitary Cp*inputEmbedding Cp=inputEmbedding Cp*(P:Op (Bits (a+(b+1)))):=abx
  have ht:(P:Op (Bits (a+(b+1))))ᴴ*(Z:Op (Bits (a+(b+1))))*(P:Op (Bits (a+(b+1))))=
      (T:Op (Bits (a+(b+1)))):=by
    have hf:(fun z:Bits a=> star B*
      cv (fun _=> false) (gy (Zal b)) (w2 (Zal b))
        (bn (a1 (af (p z)) (af (q z))))*B)=
        (fun z:Bits a=> cv x y hxy
          (bn (a1 (af (p z)) (af (q z))))):=by
      funext z
      apply ZaC
      have he:=DV e x y hxy
        (bn (a1 (af (p z)) (af (q z))))
      simpa only [B,e,hx,hy,ZbA,ZcX,Zcv] using he
    have he:=congrArg (fun f=> (a3 f:Op (Bits (a+(b+1))))) hf
    simp only [ss,AR] at he
    exact he
  let V':=star P*V*P
  let D:=b8 (b8 Cp C) Cq
  have hfirst:=composeCircuit_clean_intertwines Cp C ab_ (P:Op (Bits (a+(b+1)))) V hp xZ
  have hfirstout:=wE Cp C ab_ hout
  have hD:circuitUnitary D*inputEmbedding D=inputEmbedding D*(V':Op (Bits (a+(b+1)))):=by
    have h:=composeCircuit_clean_intertwines (b8 Cp C) Cq hfirstout
      ((V:Op (Bits (a+(b+1))))*P) (P:Op (Bits (a+(b+1))))ᴴ hfirst acR
    simpa only [V',ZbA,ZcX,Zcv,Zad] using h
  refine ⟨V',D,?_,wE _ _ hfirstout acS,hD,?_⟩
  · change circuitSize (b8 (b8 Cp C) Cq) ≤ _
    rw [wN,wN]
    simp only [Zfh] at ab8
    unfold gk
    omega
  · intro u v
    change ‖((P:Op (Bits (a+(b+1))))ᴴ*(V:Op (Bits (a+(b+1))))*(P:Op (Bits (a+(b+1))))) u v-
      (T:Op (Bits (a+(b+1)))) u v‖ ≤ _
    rw [← ht]
    have hP:(P:Op (Bits (a+(b+1))))=
        (ah (d7 a e):Op (Bits (a+(b+1)))):=
      registerSuffixPermutation_unitary a e
    rw [hP,ou,l7,pQ,
      l7,pQ]
    exact Zu _ _
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Hf {a:Type} [Fintype a] [DecidableEq a]
    (U V U' V':Zab a ℂ) (δ ε:ℝ) (hδ:0 ≤ δ) (hε:0 ≤ ε)
    (hU:∀ i j,‖(U:Op a) i j-(U':Op a) i j‖ ≤ δ)
    (hV:∀ i j,‖(V:Op a) i j-(V':Op a) i j‖ ≤ ε) (i j:a):
    ‖((U*V:Zab a ℂ):Op a) i j-
      ((U'*V':Zab a ℂ):Op a) i j‖ ≤ (Zaa a:ℝ)*(δ+ε):=by
  change ‖((U:Op a)*(V:Op a)) i j-((U':Op a)*(V':Op a)) i j‖ ≤ _
  have he:((U:Op a)*(V:Op a)) i j-((U':Op a)*(V':Op a)) i j=
      ∑ k,(((U:Op a) i k-(U':Op a) i k)*(V:Op a) k j+
        (U':Op a) i k*((V:Op a) k j-(V':Op a) k j)):=by
    simp only [Zav,← Zfr]
    apply Zaj rfl
    intro k hk
    ring
  rw [he]
  calc
    _ ≤ ∑ k,‖((U:Op a) i k-(U':Op a) i k)*(V:Op a) k j+
        (U':Op a) i k*((V:Op a) k j-(V':Op a) k j)‖:=norm_sum_le _ _
    _ ≤ ∑ _k:a,(δ+ε):=by
      apply ZbV
      intro k hk
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      have h1:=mul_le_mul (hU i k) (entry_norm_bound_of_unitary V.property k j) (norm_nonneg _) hδ
      have h2:=mul_le_mul (entry_norm_bound_of_unitary U'.property i k) (hV k j) (norm_nonneg _) (by norm_num)
      simpa only [mul_one,one_mul] using add_le_add h1 h2
    _=_:=by simp [mul_add]
lemma OA {a:Type} [Fintype a] [DecidableEq a]
    (factors:List (Zab a ℂ×Zab a ℂ))
    (δ:ℝ) (hδ:0 ≤ δ)
    (h:∀ p ∈ factors,∀ i j,‖(p.1:Op a) i j-(p.2:Op a) i j‖ ≤ δ):
    ∀ i j,‖((factors.map ZaU).prod:Op a) i j-
      ((factors.map Zbb).prod:Op a) i j‖ ≤
        (factors.length:ℝ)*(Zaa a+1:ℝ)^factors.length*δ:=by
  induction factors with
  | nil=> intro i j;simp
  | cons p factors ih=>
    intro i j
    have ht:=ih (by intro q hq;exact h q (by simp [hq]))
    have hN:(0:ℝ) ≤ Zaa a:=ZbU _
    have hq:1 ≤ (Zaa a+1:ℝ)^factors.length:=one_le_pow₀ (by linarith [hN])
    have hm:=Hf p.1 (factors.map ZaU).prod p.2
      (factors.map Zbb).prod δ ((factors.length:ℝ)*(Zaa a+1:ℝ)^factors.length*δ)
      hδ (by positivity) (h p (by simp)) ht i j
    simp only [ZcE,Zcc,ZaD,Zcw,Zcx,pow_succ]
    apply hm.trans
    have hn:(0:ℝ) ≤ factors.length:=ZbU _
    have hdq:δ ≤ (Zaa a+1:ℝ)^factors.length*δ:=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hδ
    calc
      _ ≤ (Zaa a:ℝ)*((Zaa a+1:ℝ)^factors.length*δ+
          (factors.length:ℝ)*(Zaa a+1:ℝ)^factors.length*δ):=by gcongr
      _=(Zaa a:ℝ)*((factors.length+1:ℝ)*(Zaa a+1:ℝ)^factors.length*δ):=by ring
      _ ≤ (Zaa a+1:ℝ)*((factors.length+1:ℝ)*(Zaa a+1:ℝ)^factors.length*δ):=by gcongr;linarith
      _=_:=by ring
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma yc {n:ℕ} (factors:List (Zab (Bits n) ℂ)) (s:ℕ)
    (h:∀ U ∈ factors,∃ C:Circuit n n,circuitSize C ≤ s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(U:Op (Bits n))):
    ∃ C:Circuit n n,circuitSize C ≤ n+factors.length*s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(factors.prod:Op (Bits n)):=by
  induction factors with
  | nil=>
    refine ⟨gX [],by simp [circuitSize],fun _=> rfl,?_⟩
    simp [circuitUnitary,nn]
  | cons U factors ih=>
    obtain ⟨C,yu,hout,xZ⟩:=ih (by intro V hV;exact h V (by simp [hV]))
    obtain ⟨D,ab3,aby,aaq⟩:=h U (by simp)
    refine ⟨b8 C D,?_,wE C D hout aby,?_⟩
    · rw [wN,ZaD,Nat.succ_mul]
      omega
    · exact composeCircuit_clean_intertwines C D hout _ _ xZ aaq
lemma an {n:ℕ}
    (factors:List (Zab (Bits n) ℂ)) (s:ℕ) (δ:ℝ) (hδ:0 ≤ δ)
    (h:∀ U ∈ factors,∃ (V:Zab (Bits n) ℂ) (C:Circuit n n),
      circuitSize C ≤ s ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits n)) ∧
      ∀ i j,‖(V:Op (Bits n)) i j-(U:Op (Bits n)) i j‖ ≤ δ):
    ∃ (V:Zab (Bits n) ℂ) (C:Circuit n n),
      circuitSize C ≤ n+factors.length*s ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits n)) ∧
      ∀ i j,‖(V:Op (Bits n)) i j-(factors.prod:Op (Bits n)) i j‖ ≤
        (factors.length:ℝ)*(2^n+1:ℝ)^factors.length*δ:=by
  let V (t:{U // U ∈ factors}):=(h t.val t.property).choose
  let C (t:{U // U ∈ factors}):=(h t.val t.property).choose_spec.choose
  have hs (t:{U // U ∈ factors}):circuitSize (C t) ≤ s ∧
      (∀ i,((C t).output i).val=i.val) ∧
      circuitUnitary (C t)*inputEmbedding (C t)=inputEmbedding (C t)*(V t:Op (Bits n)) ∧
      ∀ i j,‖(V t:Op (Bits n)) i j-(t.val:Op (Bits n)) i j‖ ≤ δ:=
    (h t.val t.property).choose_spec.choose_spec
  let approx:=factors.attach.map V
  obtain ⟨D,yu,hout,xZ⟩:=yc approx s (by
    intro U hU
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hU
    exact ⟨C t,(hs t).1,(hs t).2.1,(hs t).2.2.1⟩)
  refine ⟨approx.prod,D,?_,hout,xZ,?_⟩
  · simpa only [approx,ZcQ,List.length_attach] using yu
  · let pairs:=factors.attach.map (fun t=> (V t,t.val))
    have he:=OA pairs δ hδ (by
      intro p hp
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hp
      exact (hs t).2.2.2)
    have hfirst:pairs.map ZaU=approx:=by simp only [pairs,List.map_map];rfl
    have hsecond:pairs.map Zbb=factors:=by
      simp only [pairs,List.map_map,ZbR]
      exact List.attach_map_subtype_val factors
    rw [hfirst,hsecond] at he
    simpa only [pairs,ZcQ,List.length_attach,Zdp,Zan,
      ZeH,ZdH,Zed] using he
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
lemma unitaryProduct_precision_factor (n M r:ℕ):
    (M:ℝ)*(2^n+1:ℝ)^M*((2:ℝ)^(r+(n+2)*M))⁻¹ ≤ ((2:ℝ)^r)⁻¹:=by
  have hM:(M:ℝ) ≤ (2:ℝ)^M:=by exact_mod_cast (Nat.lt_two_pow_self.le:M ≤ 2^M)
  have hN:(2^n+1:ℝ) ≤ (2:ℝ)^(n+1):=by
    rw [pow_succ]
    have h:(1:ℝ) ≤ 2^n:=one_le_pow₀ (by norm_num)
    linarith
  have he:(2:ℝ)^M*((2:ℝ)^(n+1))^M=(2:ℝ)^((n+2)*M):=by
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  calc
    _ ≤ (2:ℝ)^M*((2:ℝ)^(n+1))^M*((2:ℝ)^(r+(n+2)*M))⁻¹:=by gcongr
    _=((2:ℝ)^r)⁻¹:=by rw [he,pow_add];field_simp
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
lemma AD {a N b A s:ℕ} (ha:0 < a)
    (e:Fin N ↪ Bits (b+1)) (i:Fin N) (w:Bits a → Fin N → ℕ)
    (P:Finset (Fin N) → Bits a → Bits A) (hA:0 < A)
    (hp:∀ S,aj (P S) s)
    (Z4:∀ S z,af (P S z)=∑ k ∈ S,w z k)
    (S:Finset (Fin N)) (hi:i∈S) (js:List (Fin N)) (hjs:js.Nodup)
    (aaP:∀ j∈js,j∉S) (r:ℕ):
    ∀ U ∈ d0 e i w S js,
      ∃ (V:Zab (Bits (a+(b+1))) ℂ) (C:Circuit (a+(b+1)) (a+(b+1))),
        circuitSize C ≤ gk a b A s s r ∧
        (∀ k,(C.output k).val=k.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a+(b+1)))) ∧
        ∀ u v,‖(V:Op (Bits (a+(b+1)))) u v-(U:Op (Bits (a+(b+1)))) u v‖ ≤ ((2:ℝ)^r)⁻¹:=by
  induction js generalizing S with
  | nil=> intro U hU;exact Zcb (Zcj hU)
  | cons j js ih=>
    intro U hU
    have hn:=List.nodup_cons.mp hjs
    have hj:=aaP j (by simp)
    have hij:i≠j:=by intro he;exact hj (he ▸ hi)
    have htail:∀ k∈js,k∉insert j S:=by
      intro k hk hh
      rcases Finset.mem_insert.mp hh with he|he
      · exact hn.1 (he ▸ hk)
      · exact aaP k (by simp [hk]) he
    simp only [d0,Zca] at hU
    rcases hU with rfl|hU
    · have hvalid:∀ z,af (P S z) ≤ af (P (insert j S) z):=by
        intro z
        rw [Z4,Z4]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) (by intros;exact ZaE _)
      have h:=Dr ha (e i) (e j) (fun he=> hij (e.injective he))
        (P S) (P (insert j S)) (hp S) (hp (insert j S)) hA hvalid r
      simpa only [mm,dif_pos hij,Z4] using h
    · exact ih (insert j S) (ZeB hi) hn.2 htail U hU
lemma xG {a N b A s:ℕ} (ha:0 < a)
    (e:Fin N ↪ Bits (b+1)) (i:Fin N) (w:Bits a → Fin N → ℕ)
    (P:Finset (Fin N) → Bits a → Bits A) (hA:0 < A)
    (hp:∀ S,aj (P S) s)
    (Z4:∀ S z,af (P S z)=∑ k ∈ S,w z k) (r:ℕ):
    ∃ (V:Zab (Bits (a+(b+1))) ℂ) (C:Circuit (a+(b+1)) (a+(b+1))),
      circuitSize C ≤ a+(b+1)+(N-1)*gk a b A s s
        (r+(a+(b+1)+2)*(N-1)) ∧
      (∀ k,(C.output k).val=k.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a+(b+1)))) ∧
      ∀ u v,‖(V:Op (Bits (a+(b+1)))) u v-
        (a3 (fun z=> qf (aa e)
          (a6 e) (jC i (w z))):Op (Bits (a+(b+1)))) u v‖ ≤
          ((2:ℝ)^r)⁻¹:=by
  let factors:=d0 e i w {i} (gU i)
  have hlen:factors.length=N-1:=by simp only [factors,Df,gU,
    Finset.length_toList,Finset.card_erase_of_mem (Zat i),ZbY,Zan]
  have h:=AD ha e i w P hA hp Z4 {i}
    (Finset.mem_singleton_self i) (gU i) (Finset.univ.erase i).nodup_toList (by
      intro j hj
      simpa only [Zfq] using (show j≠i by simpa only [gU,Finset.mem_toList,
        Zdo,Zat,and_true] using hj))
    (r+(a+(b+1)+2)*(N-1))
  obtain ⟨V,C,yu,hout,xZ,Zu⟩:=an factors
    (gk a b A s s (r+(a+(b+1)+2)*(N-1)))
    (((2:ℝ)^(r+(a+(b+1)+2)*(N-1)))⁻¹) (by positivity) h
  refine ⟨V,C,by simpa only [hlen] using yu,hout,xZ,?_⟩
  have he:=EX e i w
  intro u v
  rw [← he]
  exact (Zu u v).trans (by simpa only [hlen] using unitaryProduct_precision_factor (a+(b+1)) (N-1) r)
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
lemma Ik (n:ℕ) (hn:0 < n) (r:ℕ):
    ∃ (V:Zab (Bits (ct n)) ℂ)
      (C:Circuit (ct n) (ct n)),
      circuitSize C ≤ n2 n r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ct n))) ∧
      ∀ x y,‖(V:Op (Bits (ct n))) x y-
        (g1 n hn:Op (Bits (ct n))) x y‖ ≤
          ((2:ℝ)^r)⁻¹:=by
  have h:=xG (a:=n*n) (by positivity)
    (aM (n*n)) (⟨0,by positivity⟩:Fin (n*n)) tn
    oy (yt _ _)
    (I4 n hn) FR r
  exact h
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma xS {n v:ℕ} (e:Fin n ↪ Fin v) (env:aS e → Bool)
    (x:Bits n) (i:Fin n):aJ e env x (e i)=x i:=
  congrFun (congrArg ZaU (aR e env x)) i
lemma wQ {n v:ℕ} (C:Circuit n n) (e:Fin n ↪ Fin v):
    circuitSize (cS C e)=v+circuitSize C:=by
  simp only [circuitSize,cS,ZcQ]
  omega
lemma T0 {n v:ℕ} (C:Circuit n n) (e:Fin n ↪ Fin v):
    circuitUnitary (cS C e)=aP (d6 C e) (circuitUnitary C):=by
  change (C.gates.map (wx (d6 C e))).foldl
    (fun (U:Op (Bits (v+C.wires))) g=> gateMatrix g*U) 1=
      aP (d6 C e) (C.gates.foldl (fun U g=> gateMatrix g*U) 1)
  rw [← vr (d6 C e),foldl_mapGate_lift]
lemma Ru {n v:ℕ} (C:Circuit n n) (e:Fin n ↪ Fin v)
    (env:aS e → Bool) (x:Bits n):
    aU (d6 C e) (dN (cS C e) (aJ e env x))=
      (dN C x,i6 C e env):=by
  apply ZaA
  · funext i
    change dN (cS C e) (aJ e env x) (d6 C e i)=dN C x i
    by_cases hi:i.val < n
    · have he:(d6 C e i).val=(e ⟨i.val,hi⟩).val:=by
        simp only [d6,Zas,dif_pos hi]
      have hv:(d6 C e i).val < v:=by rw [he];exact (e ⟨i.val,hi⟩).isLt
      simp only [dN,dif_pos hi,dif_pos hv]
      have he':(⟨(d6 C e i).val,hv⟩:Fin v)=e ⟨i.val,hi⟩:=Zak he
      rw [he',xS]
    · have he:(d6 C e i).val=v+i.val:=by
        simp only [d6,Zas,dif_neg hi]
      have hv:¬(d6 C e i).val < v:=by rw [he];omega
      simp only [dN,dif_neg hi,dif_neg hv]
  · funext t
    change dN (cS C e) (aJ e env x) t.val=i6 C e env t
    by_cases ht:t.val.val < v
    · simp only [dN,dif_pos ht,i6,dif_pos ht]
      have h:=congrFun (congrArg Zbb (aR e env x))
      exact h ⟨⟨t.val.val,ht⟩,by
        intro i hi
        apply t.property ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩
        apply Zak
        simp only [d6,Zas,dif_pos i.isLt]
        exact congrArg ZaV hi⟩
    · simp only [dN,dif_neg ht,i6,dif_neg ht]
lemma w_ {a b:ℕ} (C:Circuit a b):
    inputEmbedding C=aa (⟨dN C,HI C⟩:Bits a ↪ Bits C.wires):=by
  ext x y
  rw [xU]
  simp only [aa,Zas]
  split_ifs <;> simp_all
lemma selectedCircuit_clean {n v:ℕ} (C:Circuit n n) (e:Fin n ↪ Fin v)
    (U:Op (Bits n)) (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*U):
    circuitUnitary (cS C e)*inputEmbedding (cS C e)=
      inputEmbedding (cS C e)*aP e U:=by
  let D:=cS C e
  let f:=d6 C e
  have henv (env:aS e → Bool):
      circuitUnitary D*inputEmbedding D*aa (aJ e env)=
        inputEmbedding D*aP e U*aa (aJ e env):=by
    let A:Op (Bits (v+C.wires)):=circuitUnitary D
    let E:Matrix (Bits (v+C.wires)) (Bits v) ℂ:=inputEmbedding D
    change A*E*aa (aJ e env)=E*aP e U*aa (aJ e env)
    have hA:A=aP f (circuitUnitary C):=T0 C e
    let J:=aa (aJ f (i6 C e env))
    have hE:J*inputEmbedding C=E*aa (aJ e env):=by
      change J*inputEmbedding C=inputEmbedding D*aa (aJ e env)
      rw [w_ C,w_ D,inclusion_mul_inclusion,inclusion_mul_inclusion]
      congr 1
      apply ZbT
      intro x
      change aJ f (i6 C e env) (dN C x)=dN D (aJ e env x)
      apply (aU f).injective
      rw [aR,Ru]
    rw [Zad,← hE,hA,← Zad,
      liftWireMatrix_attach_intertwines,Zad,hC,← Zad,hE]
    rw [Zad _ (aP e U),liftWireMatrix_attach_intertwines]
    simp only [Zad]
  apply Matrix.ext
  intro z x
  let env:aS e → Bool:=fun t=> x t.val
  let y:Bits n:=fun i=> x (e i)
  have hx:aJ e env y=x:=by
    apply (aU e).injective
    rw [aR]
    rfl
  have hh:=congrArg (fun A=> A z y) (henv env)
  rw [wG,wG] at hh
  simpa only [ZaY,id_eq,hx] using hh
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma liftWireUnitary_entry_error {v w:ℕ} (e:Fin v ↪ Fin w) (U V:Zab (Bits v) ℂ)
    (δ:ℝ) (hδ:0 ≤ δ) (h:∀ x y,‖(V:Op (Bits v)) x y-(U:Op (Bits v)) x y‖ ≤ δ) (x y:Bits w):
    ‖(c6 e V:Op (Bits w)) x y-(c6 e U:Op (Bits w)) x y‖ ≤ δ:=by
  change ‖aP e (V:Op (Bits v)) x y-aP e (U:Op (Bits v)) x y‖ ≤ δ
  rw [jb,jb]
  split_ifs
  · exact h _ _
  · simpa only [sub_self,norm_zero] using hδ
lemma selectedCircuit_clean_permutation {v w:ℕ} (e:Fin v ↪ Fin w) (p:Bits v ≃ Bits v)
    (C:Circuit v v) (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*(ah p:Op (Bits v))):
    circuitUnitary (cS C e)*inputEmbedding (cS C e)=
      inputEmbedding (cS C e)*(ah (fT e p):Op (Bits w)):=by
  have h:=selectedCircuit_clean C e _ hC
  rwa [liftWireMatrix_permutation] at h
lemma de {a:Type} [Fintype a] [DecidableEq a]
    (p:a ≃ a) (x:a):(ah p:Op a)*ᵥbasisColumn x=ak (p x):=by
  rw [matrix_mulVec_basisColumn]
  funext y
  simp only [eo,ak]
lemma exists_cleanLiftApproximation {v w s:ℕ} (e:Fin v ↪ Fin w)
    (U:Zab (Bits v) ℂ) (δ:ℝ) (hδ:0 ≤ δ)
    (h:∃ (V:Zab (Bits v) ℂ) (C:Circuit v v),circuitSize C ≤ s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits v)) ∧
      ∀ x y,‖(V:Op (Bits v)) x y-(U:Op (Bits v)) x y‖ ≤ δ):
    ∃ (V:Zab (Bits w) ℂ) (C:Circuit w w),circuitSize C ≤ w+s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits w)) ∧
      ∀ x y,‖(V:Op (Bits w)) x y-(c6 e U:Op (Bits w)) x y‖ ≤ δ:=by
  obtain ⟨V,C,yu,hout,xZ,Lr⟩:=h
  refine ⟨c6 e V,cS C e,?_,fun _=> rfl,selectedCircuit_clean C e V xZ,?_⟩
  · rw [wQ]
    omega
  · exact liftWireUnitary_entry_error e U V δ hδ Lr
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma w4 {ι:Type} (i₀:ι) (w N:ℕ):
    aj (fun _:ι → Bool=> au w N) (3*w):=by
  have h:=x8 (fun _:ι → Bool=> au w N) (fun j=> hp_const i₀ (Zay N j.val))
  convert h using 1 <;> first | rfl | omega
lemma wJ {ι:Type} {w sp sq:ℕ} (hw:0 < w) (op:WordOp)
    (p q:(ι → Bool) → Fin w → Bool) (hp:aj p sp) (hq:aj q sq):
    aj (fun x=> op.wordValue (p x) (q x)) (sp+sq+op.cost w):=by
  have h:=hp_comp (xi hp hq)
    (Mx (Zaq (⟨0,hw⟩:Fin w)) hw op Zaq Zar)
  convert h using 1 <;> rfl
lemma HZ {ι:Type} {w q s:ℕ} (hw:0 < w)
    (p:(ι → Bool) → Fin w → Bool) (hp:aj p s):
    aj (fun x=> nk q (p x)) (s+3*q):=by
  have h:=hp_comp hp (hp_padWord (⟨0,hw⟩:Fin w) id (r:=q))
  convert h using 1 <;> rfl
lemma KF {ι:Type} {a b sp sq:ℕ}
    (p:(ι → Bool) → Fin a → Bool) (q:(ι → Bool) → Fin b → Bool)
    (hp:aj p sp) (hq:aj q sq):
    aj (fun x=> Zao (p x) (q x)) (sp+sq):=by
  have h:=hp_map (xi hp hq) (Zao Zaq Zar)
  convert h using 1
  funext x j
  refine Zao (fun i=> ?_) (fun i=> ?_) j <;>
    simp only [ZaS,ZaT,ZbR,Zbt,ZaP]
end BooleanPrograms
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma F9 (w B:ℕ) (hw:0 < w):
    aj (@iH w B) (lr w):=by
  have h:=wJ hw .divide (id:(Fin w → Bool) → (Fin w → Bool)) (fun _=> au w B)
    (by convert hp_wire (id:Fin w → Fin w) using 1 <;> rfl) (w4 ⟨0,hw⟩ w B)
  apply hp_mono h
  have hc:=WordOp.x6 w .divide
  unfold lr
  omega
lemma Ti (w B:ℕ) (hw:0 < w):
    aj (@jU w B) (2*lr w):=by
  have h:=wJ hw .multiply (iH B) (fun _=> au w B)
    (F9 w B hw) (w4 ⟨0,hw⟩ w B)
  apply hp_mono h
  have hc:=WordOp.x6 w .multiply
  unfold lr
  omega
lemma RT (w B:ℕ) (hw:0 < w):
    aj (@mM w B) (2*lr w+eZ w):=by
  have h:=wJ hw .subtract (id:(Fin w → Bool) → (Fin w → Bool)) (jU B)
    (by convert hp_wire (id:Fin w → Fin w) using 1 <;> rfl) (Ti w B hw)
  apply hp_mono h
  have hc:=WordOp.x6 w .subtract
  omega
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma U_ (w q B:ℕ) (hw:0 < w):
    aj (@dK w q B) (qu w q):=by
  have h:=KF (fun x=> nk q (iH B x))
    (fun x=> nk q (mM B x))
    (HZ hw _ (F9 w B hw))
    (HZ hw _ (RT w B hw))
  apply hp_mono h
  unfold qu
  omega
lemma U9 (w q B:ℕ) (hw:0 < w) (hq:0 < q):
    aj (@my w q B) (qt w):=by
  let i₀:Fin (q+q):=⟨0,by omega⟩
  have hr:aj (fun y:Fin (q+q) → Bool=> nk w (fun j:Fin q=> y (j.castAdd q))) (3*w):=
    hp_padWord i₀ (fun j:Fin q=> j.castAdd q)
  have hc:aj (fun y:Fin (q+q) → Bool=> nk w (fun j:Fin q=> y (j.natAdd q))) (3*w):=
    hp_padWord i₀ (fun j:Fin q=> j.natAdd q)
  have hB:=w4 i₀ w B
  have hm:=wJ hw .multiply _ _ hr hB
  have hm':=hp_mono hm (show 3*w+3*w+WordOp.multiply.cost w ≤ 6*w+eZ w by
    have h:=WordOp.x6 w .multiply;omega)
  have ha:=wJ hw .add _ _ hm' hc
  apply hp_mono ha
  have hh:=WordOp.x6 w .add
  unfold qt
  omega
end
section
open QAlgorithms
lemma WR {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (a+s+b)):
    c7 s t x z (qW a b s t i)=
      if h:i.val < a then x ⟨i.val,h⟩ else
        if h':i.val < a+s then false else z ⟨i.val-(a+s),by omega⟩:=by
  have hi:i.val < a+s+b:=i.isLt
  simp only [c7,qW,Zas,hi,dif_pos]
lemma Ao {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (a+s+b+t)) (hi:a+s+b ≤ i.val):c7 s t x z i=false:=by
  simp only [c7]
  split_ifs <;> first | rfl | omega
lemma Wb {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (b+t+a)):
    c7 s t x z (jG a b s t i)=
      if h:i.val < b then z ⟨i.val,h⟩ else
        if h':i.val < b+t then false else x ⟨i.val-(b+t),by omega⟩:=by
  by_cases hi:i.val < b+t
  · have hna:¬ (a+s+i.val < a):=by omega
    have hns:¬ (a+s+i.val < a+s):=by omega
    have abh:a+s+i.val < a+s+b ↔ i.val < b:=by omega
    simp only [jG,Zas,dif_pos hi,c7,
      hna,hns,dif_neg,abh]
    by_cases hib:i.val < b
    · simp [hib]
    · simp [hib,hi]
  · have hsmall:i.val-(b+t) < a:=by have:=i.isLt;omega
    have hnb:¬ (i.val < b):=by omega
    simp only [jG,Zas,dif_neg hi,c7,
      hsmall,dif_pos,hnb]
    simp [hi]
lemma DH {a b s t:ℕ} (i:Fin (a+s+b+t))
    (hi:i.val < a ∨ a+s ≤ i.val):∃ j,jG a b s t j=i:=by
  rcases hi with hi|hi
  · let j:Fin (b+t+a):=⟨b+t+i.val,by omega⟩
    refine ⟨j,?_⟩
    apply Zak
    have hj:¬ (j.val < b+t):=by dsimp [j];omega
    simp [jG,j,hj]
  · let j:Fin (b+t+a):=⟨i.val-(a+s),by have:=i.isLt;omega⟩
    refine ⟨j,?_⟩
    apply Zak
    have hj:j.val < b+t:=by dsimp [j];have:=i.isLt;omega
    simp [jG,j,hj]
    omega
lemma injectionState_work {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (a+s+b+t)) (ha:a ≤ i.val) (hs:i.val < a+s):
    c7 s t x z i=false:=by
  simp only [c7,dif_neg (Nat.not_lt.mpr ha),dif_pos hs]
end
section
open QAlgorithms
lemma Yi {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed) (t:ℕ)
    (x:Bits a) (z:Bits b):
    ar ((cG F hF).map (jj (qW a b F.size t)))
      (c7 F.size t x z)=c7 F.size t x (fun j=> ZaG (F.eval x j) (z j)):=by
  let e:=qW a b F.size t
  have aai (y:Bits b):(fun j=> c7 F.size t x y (e j))=c3 F x y:=by
    funext j
    exact WR x y j
  funext i
  by_cases hi:i.val < a+F.size+b
  · let j:Fin (a+F.size+b):=⟨i.val,hi⟩
    have he:e j=i:=Zak rfl
    rw [← he,yy,aai,yR]
    exact (congrFun (aai (fun j=> ZaG (F.eval x j) (z j))) j).symm
  · have hn:∀ j,e j≠i:=by
      intro j he
      have hv:=congrArg ZaV he
      change j.val=i.val at hv
      have:=j.isLt
      omega
    rw [yh _ _ _ i hn]
    rw [Ao _ _ i (by omega),Ao _ _ i (by omega)]
lemma Xv {a b:ℕ} (G:BoolCircuit b a) (hG:G.WellFormed) (s:ℕ)
    (x:Bits a) (z:Bits b):
    ar ((cG G hG).map (jj (jG a b s G.size)))
      (c7 s G.size x z)=c7 s G.size (fun j=> ZaG (G.eval z j) (x j)) z:=by
  let e:=jG a b s G.size
  have aai (y:Bits a):(fun j=> c7 s G.size y z (e j))=c3 G z y:=by
    funext j
    exact Wb y z j
  funext i
  by_cases hi:∃ j,e j=i
  · obtain ⟨j,rfl⟩:=hi
    rw [yy,aai,yR]
    exact (congrFun (aai (fun j=> ZaG (G.eval z j) (x j))) j).symm
  · have hn:∀ j,e j≠i:=by simpa only [not_exists] using hi
    have hlo:a ≤ i.val:=by
      by_contra hh
      exact hi (DH i (Or.inl (by omega)))
    have hhi:i.val < a+s:=by
      by_contra hh
      exact hi (DH i (Or.inr (by omega)))
    rw [yh _ _ _ i hn,
      injectionState_work _ _ i hlo hhi,injectionState_work _ _ i hlo hhi]
lemma injectionProgram_apply {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed)
    (G:BoolCircuit b a) (hG:G.WellFormed) (hGF:∀ x,G.eval (F.eval x)=x) (x:Bits a):
    ar (p7 F hF G hG) (c7 F.size G.size x (fun _=> false))=
      c7 F.size G.size (fun _=> false) (F.eval x):=by
  rw [p7,cQ,Zbi,Yi]
  have hz:(fun j=> ZaG (F.eval x j) false)=F.eval x:=by funext j;cases F.eval x j <;> rfl
  rw [hz,Xv,hGF x]
  have hx:(fun j=> ZaG (x j) (x j))=(fun _=> false):=by funext j;cases x j <;> rfl
  rw [hx]
lemma Ue {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed)
    (G:BoolCircuit b a) (hG:G.WellFormed):
    (p7 F hF G hG).length ≤ 6*(F.size+G.size)+a+b:=by
  have hf:=yS F hF
  have hg:=yS G hG
  simp only [p7,ZbP,ZcQ]
  omega
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma WS {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed)
    (G:BoolCircuit b a) (hG:G.WellFormed) (x:Bits a):
    dN (vQ F hF G hG) x=c7 F.size G.size x (fun _=> false):=by
  funext i
  by_cases hi:i.val < a
  · simp [dN,c7,hi]
  · simp [dN,c7,hi]
lemma Wc {a b s t:ℕ} (x:Bits a) (z:Bits b) (j:Fin b):
    c7 s t x z (ux a b s t j)=z j:=by
  have hn:¬ (a+s+j.val < a):=by omega
  have hs:¬ (a+s+j.val < a+s):=by omega
  have hb:a+s+j.val < a+s+b:=by omega
  simp [c7,ux,hn,hs,hb]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma SU {n w:ℕ} (hn:n ≤ w) (ops:List (eH w)):
    circuitSize (k0 hn ops) ≤ w+5*ops.length:=
  Zcu (n4 ops) w
lemma zQ {a b:Type} [Fintype a] [DecidableEq a]
    (A:Matrix b a ℂ) (p:a ≃ a):A*(ah p:Op a)=A.submatrix id p:=by
  ext x y
  simp [Zav,eo,mul_ite]
lemma RA {n w:ℕ} (hn:n ≤ w) (ops:List (eH w))
    (p:Bits n ≃ Bits n)
    (h:∀ x,ar ops (lL (w:=w) x)=lL (w:=w) (p x)):
    circuitUnitary (k0 hn ops)*inputEmbedding (k0 hn ops)=
      inputEmbedding (k0 hn ops)*(ah p:Op (Bits n)):=by
  have hU:circuitUnitary (k0 hn ops)=
      (ah (ar ops):Op (Bits w)):=
    nL ops
  rw [zQ]
  ext x y
  rw [NP _ _ hU]
  change (if x=ar ops (lL y) then (1:ℂ) else 0)=_
  rw [h]
  change (if x=lL (p y) then (1:ℂ) else 0)=inputEmbedding (k0 hn ops) x (p y)
  rw [xU]
  rfl
end
section
set_option maxHeartbeats 1000000
lemma Oa (n s t:ℕ):
    ∃ ops:List (eH (n+s+n+t)),ops.length ≤ 3*n ∧
      ∀ z:Bits n,ar ops (c7 s t (fun _:Fin n=> false) z)=
        lL z:=by
  let u:=injectionPrefixWire n s t
  let v:=ux n n s t
  have hd:∀ i j,u i≠v j:=by
    intro i j he
    have hval:=congrArg (fun k:Fin (n+s+n+t)=> k.val) he
    change i.val=n+s+j.val at hval
    have:=i.isLt
    omega
  obtain ⟨ops,hlen,hu,hv,ho⟩:=exists_disjointWireSwaps u v hd
  refine ⟨ops,hlen,?_⟩
  intro z
  funext k
  by_cases hk:k.val < n
  · let j:Fin n:=⟨k.val,hk⟩
    have he:u j=k:=Zak rfl
    rw [← he,hu]
    rw [Wc]
    change z j=(if h:j.val<n then z ⟨j.val,h⟩ else false)
    rw [dif_pos j.isLt]
  · by_cases ac0:n+s ≤ k.val ∧ k.val < n+s+n
    · let j:Fin n:=⟨k.val-(n+s),by omega⟩
      have he:v j=k:=by
        apply Zak
        change n+s+j.val=k.val
        dsimp only [j]
        omega
      rw [← he,hv]
      have acf:¬(v j).val < n:=by change ¬n+s+j.val<n;omega
      have aav:c7 s t (fun _:Fin n=> false) z (u j)=false:=by
        change (if h:j.val<n then false else _)=false
        rw [dif_pos j.isLt]
      rw [aav]
      unfold lL
      rw [dif_neg acf]
    · have hku:∀ i,u i≠k:=by
        intro i he
        have hval:=congrArg (fun p:Fin (n+s+n+t)=> p.val) he
        change i.val=k.val at hval
        have:=i.isLt
        omega
      have hkv:∀ i,v i≠k:=by
        intro i he
        have hval:=congrArg (fun p:Fin (n+s+n+t)=> p.val) he
        change n+s+i.val=k.val at hval
        have:=i.isLt
        omega
      rw [ho _ _ hku hkv]
      simp only [lL,dif_neg hk,c7]
      split_ifs <;> first | rfl | omega
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma clean_booleanPermutationCircuit {n sp sq:ℕ} (p:Bits n ≃ Bits n)
    (hp:aj p sp) (hq:aj p.symm sq):
    ∃ C:Circuit n n,circuitSize C ≤ 27*n+31*(sp+sq) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(ah p:Op (Bits n)):=by
  obtain ⟨F,hF,hFs,acu⟩:=OZ hp
  obtain ⟨G,hG,hGs,adw⟩:=OZ hq
  obtain ⟨acE,adS,ab4⟩:=Oa n F.size G.size
  let ops:=p7 F hF G hG++acE
  let hn:n ≤ n+F.size+n+G.size:=by omega
  let C:=k0 hn ops
  have hGF:∀ x,G.eval (F.eval x)=x:=by
    intro x
    rw [acu,adw,p.symm_apply_apply]
  have abV (x:Bits n):lL (w:=n+F.size+n+G.size) x=
      c7 F.size G.size x (fun _:Fin n=> false):=by
    change dN (vQ F hF G hG) x=_
    exact WS F hF G hG x
  have abO (x:Bits n):ar ops (lL x)=lL (p x):=by
    rw [cQ,Zbi,abV,
      injectionProgram_apply F hF G hG hGF,ab4,acu]
  refine ⟨C,?_,fun _=> rfl,RA hn ops p abO⟩
  have hs:=SU hn ops
  have hl:=Ue F hF G hG
  simp only [ops,ZbP] at hs
  dsimp only [C,ops]
  omega
lemma clean_booleanInvolutionCircuit {n s:ℕ} (f:Bits n → Bits n) (hf:Zfs f)
    (hp:aj f s):
    ∃ C:Circuit n n,circuitSize C ≤ 27*n+62*s ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (hf.toPerm f):Op (Bits n)):=by
  have h:=clean_booleanPermutationCircuit (hf.toPerm f) hp hp
  have hc:31*(s+s)=62*s:=by omega
  rw [hc] at h
  exact h
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma UI {a b s:ℕ} (f:Bits a → Bits b) (hf:aj f s):
    aj (qv f) ((a+b)*(s+4)):=by
  have acV:aj (fun x:Bits (a+b)=> f (fun i=> x (i.castAdd b))) s:=by
    have h:=hp_comp (hp_wire (fun i:Fin a=> i.castAdd b)) hf
    simp only [ZbC] at h
    convert h using 1 <;> rfl
  apply x8
  intro i
  refine Zao (fun j=> ?_) (fun j=> ?_) i
  · have h:=hp_mono (hp_wire (fun _:Unit=> j.castAdd b)) (ZaE (s+4))
    simpa only [ZbR,qv,ZaS] using h
  · have h:=ZN (hp_map acV (fun _:Unit=> j)) (hp_wire (fun _:Unit=> j.natAdd a))
    simp only [ZbG] at h
    convert h using 1
    funext x u
    simp only [qv,ZaT,ZbR]
    cases f (fun i=> x (i.castAdd b)) j <;> cases x (j.natAdd a) <;> rfl
lemma clean_booleanOracleCircuit {a b s:ℕ} (f:Bits a → Bits b) (hf:aj f s):
    ∃ C:Circuit (a+b) (a+b),circuitSize C ≤ 27*(a+b)+62*((a+b)*(s+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (lP f):Op (Bits (a+b))):=
  clean_booleanInvolutionCircuit (qv f) (xorTargetWord_involutive f) (UI f hf)
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Zk {a b s:ℕ} (f:Bits b → Bits a) (hf:aj f s):
    aj (sW f) ((a+b)*(s+4)):=by
  have adR:aj (fun x:Bits (a+b)=> f (fun j=> x (j.natAdd a))) s:=by
    have h:=hp_comp (hp_wire (fun j:Fin b=> j.natAdd a)) hf
    simp only [ZbC] at h
    convert h using 1 <;> rfl
  apply x8
  intro k
  refine Zao (fun i=> ?_) (fun j=> ?_) k
  · have h:=ZN (hp_map adR (fun _:Unit=> i)) (hp_wire (fun _:Unit=> i.castAdd b))
    simp only [ZbG] at h
    convert h using 1
    funext x u
    simp only [sW,ZaS,ZbR]
    cases f (fun j=> x (j.natAdd a)) i <;> cases x (i.castAdd b) <;> rfl
  · have h:=hp_mono (hp_wire (fun _:Unit=> j.natAdd a)) (ZaE (s+4))
    simpa only [ZbR,sW,ZaT] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Yd {N w:ℕ} (e:Fin N ↪ Bits w) (hw:0 < w):
    aj (mn e) (N*(2*w+3)):=by
  apply x8
  intro j
  exact hp_bitsEqual_const (⟨0,hw⟩:Fin w) id (e j)
lemma Sc {N w:ℕ} (e:Fin N ↪ Bits w) (hw:0 < w):
    ∃ C:Circuit (w+N) (w+N),circuitSize C ≤ 27*(w+N)+62*((w+N)*(N*(2*w+3)+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (lP (mn e)):Op (Bits (w+N))):=
  clean_booleanOracleCircuit (mn e) (Yd e hw)
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Kn (w q B:ℕ) (hw:0 < w) (hq:0 < q):
    aj (iw w q B) (eP w q) ∧
      aj (iw w q B).symm (eP w q):=by
  have hd:=UI (@dK w q B) (U_ w q B hw)
  have he:=Zk (@my w q B) (U9 w q B hw hq)
  constructor
  · have h:=hp_comp hd he
    convert h using 1 <;> rfl
  · have h:=hp_comp he hd
    convert h using 1
    · rfl
    · unfold eP
      omega
lemma LK (w q B:ℕ) (hw:0 < w) (hq:0 < q):
    ∃ C:Circuit (w+(q+q)) (w+(q+q)),
      circuitSize C ≤ 27*(w+(q+q))+62*eP w q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (iw w q B):Op (Bits (w+(q+q)))):=by
  obtain ⟨hp,acY⟩:=Kn w q B hw hq
  have h:=clean_booleanPermutationCircuit (iw w q B) hp acY
  have he:31*(eP w q+eP w q)=62*eP w q:=by omega
  rwa [he] at h
end
section
set_option maxHeartbeats 200000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
namespace NaturalPolynomialBound
variable {ι:Type} {B f g:ι → ℕ}
lemma constant (B:ι → ℕ) (c:ℕ):NaturalPolynomialBound B (fun _=> c):=
  ⟨c,0,by intro x;simp⟩
lemma mono (hf:NaturalPolynomialBound B f) (h:∀ x,g x ≤ f x):NaturalPolynomialBound B g:=by
  obtain ⟨c,K,hf⟩:=hf
  exact ⟨c,K,fun x=> (h x).trans (hf x)⟩
lemma add (hB:∀ x,1 ≤ B x) (hf:NaturalPolynomialBound B f) (hg:NaturalPolynomialBound B g):
    NaturalPolynomialBound B (fun x=> f x+g x):=by
  obtain ⟨c,K,hf⟩:=hf
  obtain ⟨d,L,hg⟩:=hg
  refine ⟨c+d,K+L,?_⟩
  intro x
  have hK:(B x)^K ≤ (B x)^(K+L):=Zbo (hB x) (by omega)
  have hL:(B x)^L ≤ (B x)^(K+L):=Zbo (hB x) (by omega)
  calc
    _ ≤ c*(B x)^K+d*(B x)^L:=Zdv (hf x) (hg x)
    _ ≤ c*(B x)^(K+L)+d*(B x)^(K+L):=by gcongr
    _=_:=by ring
lemma mul (hf:NaturalPolynomialBound B f) (hg:NaturalPolynomialBound B g):
    NaturalPolynomialBound B (fun x=> f x*g x):=by
  obtain ⟨c,K,hf⟩:=hf
  obtain ⟨d,L,hg⟩:=hg
  refine ⟨c*d,K+L,?_⟩
  intro x
  calc
    _ ≤ (c*(B x)^K)*(d*(B x)^L):=Zdf (hf x) (hg x)
    _=_:=by rw [pow_add];ring
lemma pow (hf:NaturalPolynomialBound B f) (K:ℕ):
    NaturalPolynomialBound B (fun x=> (f x)^K):=by
  obtain ⟨c,L,hf⟩:=hf
  refine ⟨c^K,L*K,?_⟩
  intro x
  simpa only [mul_pow,pow_mul] using ZdY (hf x) K
lemma sub (hf:NaturalPolynomialBound B f) (g:ι → ℕ):
    NaturalPolynomialBound B (fun x=> f x-g x):=hf.mono (by intro x;omega)
lemma xE (hf:NaturalPolynomialBound B f):
    NaturalPolynomialBound B (fun x=> ZcS 2 (f x)):=
  hf.mono (fun x=> ZfY (Nat.lt_two_pow_self.le:f x ≤ 2^(f x)))
end NaturalPolynomialBound
end
open NaturalPolynomialBound renaming add → PPA, mul → PPM, pow → PPP, sub → PPS, xE → PPC, constant → PPK
section
set_option maxHeartbeats 200000
open BooleanPrograms

variable {ι:Type} {B q n:ι → ℕ}
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {B a b A sp sq r n:ι → ℕ}
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma LI (B q r:ℕ) (hB:0 < B) (hq:0 < q):
    ∃ (V:Zab (Bits (a2 B q)) ℂ)
      (C:Circuit (a2 B q) (a2 B q)),
      circuitSize C ≤ fF B q r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a2 B q))) ∧
      ∀ x y,‖(V:Op (Bits (a2 B q))) x y-
        (nS B q hB:Op (Bits (a2 B q))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  let ep:=jP (B*B) (ay B) (B*B) (q+q)
  let em:=f0 (B*B) (ay B) (B*B) (q+q)
  let et:=dS (B*B) (ay B) (B*B) (q+q)
  obtain ⟨V0,C0,acv,acw,abT,adx⟩:=exists_cleanLiftApproximation ep
    (g1 B hB) (((2:ℝ)^r)⁻¹) (by positivity)
    (Ik B hB r)
  obtain ⟨Cm,aca,ad2,abz⟩:=Sc (aM (B*B)) (by omega)
  obtain ⟨Ct,abY,adO,abj⟩:=LK (ay B) q B
    (by change 0 < qubits (B*B)+1;omega) hq
  let D:=cS Cm em
  let T:=cS Ct et
  let Pm:=ah (pn B q)
  let Pt:=ah (oW B q)
  let P:=ah (oX B q)
  have hD:circuitUnitary D*inputEmbedding D=inputEmbedding D*(Pm:Op (Bits (a2 B q))):=
    selectedCircuit_clean_permutation em _ Cm abz
  have hT:circuitUnitary T*inputEmbedding T=inputEmbedding T*(Pt:Op (Bits (a2 B q))):=
    selectedCircuit_clean_permutation et _ Ct abj
  have abw:(Pt:Op (Bits (a2 B q)))*(Pm:Op (Bits (a2 B q)))=
      (P:Op (Bits (a2 B q))):=kT _ _
  let V:=P*V0
  let C:=b8 (b8 C0 D) T
  have hfirst:=composeCircuit_clean_intertwines C0 D acw V0 Pm abT hD
  have houtfirst:=wE C0 D acw (fun _=> rfl)
  have xZ:circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a2 B q))):=by
    have h:=composeCircuit_clean_intertwines (b8 C0 D) T houtfirst
      ((Pm:Op (Bits (a2 B q)))*V0) Pt hfirst hT
    have hprod:(Pt:Op (Bits (a2 B q)))*((Pm:Op (Bits (a2 B q)))*V0)=
        (V:Op (Bits (a2 B q))):=by
      rw [← Zad,abw]
      rfl
    rw [hprod] at h
    exact h
  refine ⟨V,C,?_,wE _ _ houtfirst (fun _=> rfl),xZ,?_⟩
  · have hDs:circuitSize D=a2 B q+circuitSize Cm:=wQ Cm em
    have hTs:circuitSize T=a2 B q+circuitSize Ct:=wQ Ct et
    change circuitSize (b8 (b8 C0 D) T) ≤ _
    rw [wN,wN,hDs,hTs]
    unfold fF uF tf
    dsimp only [a2,ay] at acv aca abY ⊢
    omega
  · intro x y
    change ‖((P:Op (Bits (a2 B q)))*V0) x y-
      ((P:Op (Bits (a2 B q)))*aP ep (g1 B hB)) x y‖ ≤ _
    rw [l7,l7]
    exact adx _ _
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {F B q r:ι → ℕ}
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Polynomial Finset
end
section
open Finset
end
section
open Finset
end
section
end
section
open Finset
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
set_option maxHeartbeats 1200000
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Finset
end
section
end
section
set_option maxHeartbeats 200000
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {L b:Type} {A:L → Type} [Fintype L] [Fintype b]
  [DecidableEq L] [DecidableEq b] [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
end
section
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Y4 {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aj (fun x (_:Unit)=>tJ (fun j=>x (a j)) (fun j=>x (b j)))
      (2*q^2+31*q+17):=by
  by_cases hq:0<q
  swap
  · have hq0:q=0:=by omega
    subst q
    simpa only [tJ,kS,Bool.false_and,zero_pow (by decide:2≠0),Zdz,ZbC] using hp_mono (hp_const i₀ false) (by decide:3≤17)
  have hzero:aj (fun _:ι → Bool=>fun _:Fin q=>false) (3*q):=by
    have h:=x8 (fun _:ι → Bool=>fun _:Fin q=>false) (fun _=>hp_const i₀ false)
    simpa only [Zbn] using h
  have hadd:=xk (hp_wire a) hzero (hp_const i₀ true)
  have heq:=hp_comp (xi hadd (hp_wire b))
    (Lq (Zaq (⟨0,by omega⟩:Fin q)) Zaq Zar)
  have h:=hp_mul (yQ i₀ a b) (hp_neg heq)
  convert hp_mono h (show 11*q+3+(0+3*q+3+2*q^2+6*q+0+(6*q+3)+1)+1≤2*q^2+31*q+17 by omega) using 1
  funext x u
  rfl
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma A_ {ι κ:Type} [Fintype κ] (i₀:ι) {s:ℕ}
    (f:(ι → Bool) → κ → Bool)
    (h:∀ j,aj (fun x (_:Unit)=>f x j) s):
    aj (fun x (_:Unit)=>∑ j,f x j) (Zaa κ*(s+4)+3):=by
  have H:=aaM i₀ (fun x j=>f x ((Zaf κ).symm j)) (fun _=>h _)
  convert H using 1
  funext x u
  exact ((Zaf κ).symm.sum_comp (f x)).symm
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma ZG {B q:ℕ} (i₀:bG B q) (c:HookGrid B):
    aj (fun (x:bG B q → Bool) (_:Unit)=>uP x c) (22*q+15):=by
  have hr:aj (fun (x:bG B q → Bool) (_:Unit)=>match rightCell c with
      | none=>true
      | some r=>!frameGrid x r || !(kS (jw x r) (jw x c))) (11*q+7):=by
    cases h:rightCell c with
    | none=>exact hp_mono (hp_const i₀ true) (by omega)
    | some r=>
      have H:=hp_scalar_op (hp_neg (hp_wire (fun _:Unit=>(.inl r:bG B q))))
        (hp_neg (yQ i₀ (fun j=>.inr (.inl (r,j))) (fun j=>.inr (.inl (c,j))))) .or
      convert hp_mono H (show 0+1+(11*q+3+1)+1≤11*q+7 by omega) using 1
      rfl
  have hd:aj (fun (x:bG B q → Bool) (_:Unit)=>match downCell c with
      | none=>true
      | some d=>!frameGrid x d || kS (jw x c) (jw x d)) (11*q+7):=by
    cases h:downCell c with
    | none=>exact hp_mono (hp_const i₀ true) (by omega)
    | some d=>
      have H:=hp_scalar_op (hp_neg (hp_wire (fun _:Unit=>(.inl d:bG B q))))
        (yQ i₀ (fun j=>.inr (.inl (c,j))) (fun j=>.inr (.inl (d,j)))) .or
      convert hp_mono H (show 0+1+(11*q+3)+1≤11*q+7 by omega) using 1
      rfl
  convert hp_mul hr hd using 1 <;> first | rfl | omega
lemma Yb {B q:ℕ} (i₀:bG B q) (c:HookGrid B):
    aj (fun (x:bG B q → Bool) (_:Unit)=>qK x c) (2*q^2+31*q+25):=by
  unfold qK
  cases hr:rightCell c with
  | none=>exact hp_mono (hp_const i₀ false) (by omega)
  | some r=>
    cases hd:downCell c with
    | none=>
      convert hp_mono
        (hp_wire (fun _:Unit=>(.inl r:bG B q))) (show 0≤2*q^2+31*q+25 by omega) using 1
      funext x u
      simp only [Bool.and_true,eU,Zbe]
    | some d=>
      have Hsucc:=Y4 i₀ (fun j=>.inr (.inl (r,j))) (fun j=>.inr (.inl (d,j)))
      have Hor:=hp_scalar_op (hp_neg (hp_wire (fun _:Unit=>(.inl d:bG B q)))) Hsucc .or
      have H:=hp_mul (hp_wire (fun _:Unit=>(.inl r:bG B q))) Hor
      convert hp_mono H (show 0+(0+1+(2*q^2+31*q+17)+1)+1≤2*q^2+31*q+25 by omega) using 1
      rfl
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Ye {ι κ:Type} [Fintype κ] {sf sa sb:ℕ}
    {f:(ι → Bool) → Unit → Bool} {a b:(ι → Bool) → κ → Bool}
    (hf:aj f sf) (ha:aj a sa) (hb:aj b sb):
    aj (fun x j=>if f x () then a x j else b x j) (sf+sa+sb+4*Zaa κ):=by
  let J:=Unit ⊕ (κ ⊕ κ)
  have hm:aj (fun z:J → Bool=>fun j:κ=>
      if z (.inl ()) then z (.inr (.inl j)) else z (.inr (.inr j))) (Zaa κ*4):=by
    apply wF
    intro j
    exact Wl (ι:=J) (.inl ()) (.inr (.inl j)) (.inr (.inr j))
  have H:=hp_comp (xi hf (xi ha hb)) hm
  convert H using 1 <;> first | rfl | omega
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Q1 {B q:ℕ} (i₀:bG B q) (inc:Bool) (c d:HookGrid B) (j:bG B q):
    aj (fun (x:bG B q → Bool) (_:Unit)=>q_ inc x c d j) (iK q):=by
  cases j with
  | inl a=>
    convert hp_mono (hp_wire (fun _:Unit=>(.inl a:bG B q)))
      (show 0≤ iK q by omega) using 1
    rfl
  | inr j=>
    cases j with
    | inr a=>
      convert hp_mono (hp_const i₀ (decide (a=d))) (show 3≤ iK q by unfold iK;omega) using 1
      rfl
    | inl p=>
      obtain ⟨a,j⟩:=p
      by_cases had:a=d
      · simp only [q_,if_pos had]
        convert hp_mono (hp_wire (fun _:Unit=>(.inr (.inl (c,j)):bG B q)))
          (show 0≤ iK q by omega) using 1
        rfl
      · by_cases hac:a=c
        · simp only [q_,if_neg had,if_pos hac]
          cases inc with
          | false=>
            have hq:0<q:=ZaE j.val |>.trans_lt j.isLt
            have H:=wJ hq .subtract
              (fun (x:bG B q → Bool)=>jw x d) (fun _=>au q 1)
              (hp_wire (fun k=>(.inr (.inl (d,k)):bG B q))) (w4 i₀ q 1)
            have H':=hp_map H (fun _:Unit=>j)
            convert hp_mono H' (show 0+3*q+WordOp.cost q .subtract≤ iK q by
              dsimp only [WordOp.cost,iK];omega) using 1
            rfl
          | true=>
            have hz:aj (fun _:bG B q → Bool=>fun _:Fin q=>false) (3*q):=by
              convert x8 (fun _:bG B q → Bool=>fun _:Fin q=>false) (fun _=>hp_const i₀ false) using 1
              omega
            have H:=xk (hp_wire (fun k=>(.inr (.inl (d,k)):bG B q))) hz (hp_const i₀ true)
            have H':=hp_map H (fun _:Unit=>j)
            convert hp_mono H' (show 0+3*q+3+2*q^2+6*q≤ iK q by unfold iK;omega) using 1
            rfl
        · simp only [q_,if_neg had,if_neg hac]
          convert hp_mono (hp_wire (fun _:Unit=>(.inr (.inl (a,j)):bG B q)))
            (show 0≤ iK q by omega) using 1
          rfl
lemma Uk {B q:ℕ} (i₀:bG B q) (c:HookGrid B) (j:bG B q):
    aj (fun (x:bG B q → Bool) (_:Unit)=>lH c x j) (vi q):=by
  have hr:aj (fun (x:bG B q → Bool) (_:Unit)=>
      (match rightCell c with | none=>x | some d=>bif eU x d then q_ true x c d else x) j)
      (iK q+4):=by
    cases h:rightCell c with
    | none=>convert hp_mono (hp_wire (fun _:Unit=>j)) (show 0≤ iK q+4 by omega) using 1 <;> rfl
    | some d=>
      have H:=wH (hp_wire (fun _:Unit=>(.inl d:bG B q)))
        (Q1 i₀ true c d j) (hp_wire (fun _:Unit=>j))
      convert H using 1
      · funext x u
        dsimp only [eU,Zbe]
        by_cases hx:x (.inl d)=true
        · simp only [hx,cond_true,if_true]
        · have hf:x (.inl d)=false:=Bool.eq_false_iff.mpr hx
          simp only [hf,cond_false,Zbf,if_false]
      · omega
  have hd:aj (fun (x:bG B q → Bool) (_:Unit)=>
      (match downCell c with | none=>x | some d=>bif eU x d then q_ false x c d else x) j)
      (iK q+4):=by
    cases h:downCell c with
    | none=>convert hp_mono (hp_wire (fun _:Unit=>j)) (show 0≤ iK q+4 by omega) using 1 <;> rfl
    | some d=>
      have H:=wH (hp_wire (fun _:Unit=>(.inl d:bG B q)))
        (Q1 i₀ false c d j) (hp_wire (fun _:Unit=>j))
      convert H using 1
      · funext x u
        dsimp only [eU,Zbe]
        by_cases hx:x (.inl d)=true
        · simp only [hx,cond_true,if_true]
        · have hf:x (.inl d)=false:=Bool.eq_false_iff.mpr hx
          simp only [hf,cond_false,Zbf,if_false]
      · omega
  have H:=wH (ZG i₀ c) (hp_wire (fun _:Unit=>j))
    (wH (Yb i₀ c) hr hd)
  convert H using 1
  · funext x u
    unfold lH
    split_ifs <;> rfl
  · unfold vi
    omega
lemma ZV {B q:ℕ} (i₀:bG B q):
    aj (fun x:bG B q → Bool=>qP x) (v_ B q):=by
  unfold v_
  apply wF
  intro j
  have H:=A_ i₀ (fun (x:bG B q → Bool) c=>vR x c*lH c x j)
    (fun c=>hp_mul (hp_wire (fun _:Unit=>(.inr (.inr c):bG B q))) (Uk i₀ c j))
  convert H using 1
  · rfl
  · simp only [HookGrid,ZaL,Zan]
    ring
end HookContent
end
section
namespace HookContent
lemma Y7 (B:ℕ):(gridOrder B).length=B*B:=by
  simp only [gridOrder,ZcQ,Zfh,Zgd]
end HookContent
end
section
namespace BooleanPrograms
lemma aaz {ι:Type} {f:(ι → Bool) → ι → Bool} {s:ℕ} (hf:aj f s) (t:ℕ):
    aj (fun x=>(f^[t]) x) (t*s):=by
  induction t with
  | zero=>convert hp_wire (fun j:ι=>j) using 1 <;> first | rfl | simp
  | succ t ih=>
    have H:=hp_comp ih hf
    convert H using 1
    · funext x
      exact Zfv f t x
    · ring
lemma aa2 {ι I:Type} {f:I → (ι → Bool) → ι → Bool} {s:ℕ}
    (hf:∀ i,aj (f i) s) (xs:List I):
    aj (fun x=>xs.foldl (fun z i=>f i z) x) (xs.length*s):=by
  induction xs with
  | nil=>convert hp_wire (fun j:ι=>j) using 1 <;> first | rfl | simp
  | cons i xs ih=>
    have H:=hp_comp (hf i) ih
    convert H using 1
    · rfl
    · simp only [ZaD]
      ring
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Y1 {B q:ℕ} (i₀:bG B q) (c:HookGrid B):
    aj (fun x:bG B q → Bool=>tH c x) (Zaa (bG B q)*3):=by
  apply wF
  intro j
  cases j with
  | inl a=>
    convert hp_mono (hp_wire (fun _:Unit=>(.inl a:bG B q))) (by decide:0≤3) using 1
    rfl
  | inr j=>
    cases j with
    | inl a=>
      convert hp_mono (hp_wire (fun _:Unit=>(.inr (.inl a):bG B q))) (by decide:0≤3) using 1
      rfl
    | inr a=>exact hp_const i₀ (decide (a=c))
lemma hp_wordTableauCell {B q:ℕ} (i₀:bG B q) (c:HookGrid B):
    aj (fun x:bG B q → Bool=>qJ c x) (vy B q):=by
  have hr:=hp_comp (Y1 i₀ c) (aaz (ZV i₀) (2*B))
  have H:=Ye (hp_wire (fun _:Unit=>(.inl c:bG B q))) hr (hp_wire (fun j:bG B q=>j))
  convert H using 1
  · funext x j
    unfold qJ
    dsimp only [eU,Zbe]
    by_cases hc:x (.inl c)=true
    · rw [if_pos hc,if_pos hc]
    · rw [if_neg hc,if_neg hc]
  · unfold vy
    omega
lemma Uj {B q:ℕ} (i₀:bG B q):
    aj (fun x:bG B q → Bool=>pD x) (qI B q):=by
  have H:=aa2 (fun c=>hp_wordTableauCell i₀ c) (gridOrder B)
  convert H using 1
  · rfl
  · unfold qI
    rw [Y7]
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma hp_tableauOutputWord {B q:ℕ} (i₀:bG B q) (c:HookGrid B) (j:Fin q):
    aj (fun (x:bG B q → Bool) (_:Unit)=>l_ x c j) (2*q^2+10*q+10):=by
  have hq:0<q:=ZaE j.val |>.trans_lt j.isLt
  have Hsub:=wJ hq .subtract
    (fun (x:bG B q → Bool)=>jw x c) (fun _=>au q (B+1))
    (hp_wire (fun k=>(.inr (.inl (c,k)):bG B q))) (w4 i₀ q (B+1))
  have H:=wH (hp_wire (fun _:Unit=>(.inl c:bG B q)))
    (hp_map Hsub (fun _:Unit=>j)) (hp_const i₀ (au q 0 j))
  convert H using 1
  · funext x u
    unfold l_
    dsimp only [eU,Zbe,WordOp.wordValue]
    by_cases hg:x (.inl c)=true
    · rw [if_pos hg,if_pos hg]
    · rw [if_neg hg,if_neg hg]
  · dsimp only [WordOp.cost]
    omega
lemma WU {B q:ℕ} (i₀:bG B q):
    aj (fun x:bG B q → Bool=>pj x)
      (qI B q+B*B*q*(2*q^2+10*q+10)):=by
  have Hout:=wF (fun (x:bG B q → Bool) (j:HookGrid B×Fin q)=>l_ x j.1 j.2)
    (fun j=>hp_tableauOutputWord i₀ j.1 j.2)
  have H:=hp_comp (Uj i₀) Hout
  convert H using 1
  · rfl
  · simp only [HookGrid,ZaL,Zan]
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
namespace HookContent
open BooleanPrograms
end HookContent
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Wn {a b w s:ℕ} (input:Fin a → Fin w) (target:Fin w → Option (Fin b))
    (f:Bits a → Bits b) (hf:aj f s):
    aj (bO input target f) (w*(s+4)):=by
  have hread:aj (fun x:Bits w=>f (fun k=>x (input k))) s:=by
    have hh:=hp_comp (hp_wire input) hf
    convert hh using 1 <;> first | rfl | omega
  apply x8
  intro i
  cases hi:target i with
  | none=>
    have hh:=hp_mono (hp_wire (fun _:Unit=>i)) (show 0 ≤ s+4 from ZaE _)
    simpa only [bO,hi,ZbR] using hh
  | some j=>
    have hh:=ZN (hp_wire (fun _:Unit=>i)) (hp_map hread (fun _:Unit=>j))
    convert hh using 1
    · funext x u
      simp only [bO,hi,Zbe]
      cases x i <;> cases f (fun k=>x (input k)) j <;> rfl
    · omega
lemma clean_computedXorWireCircuit {a b w s:ℕ} (input:Fin a → Fin w) (target:Fin w → Option (Fin b))
    (f:Bits a → Bits b) (adH:∀ k,target (input k)=none) (hf:aj f s):
    ∃ C:Circuit w w,circuitSize C ≤ 27*w+62*(w*(s+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (computedXorWirePermutation input target f adH):Op (Bits w)):=
  clean_booleanInvolutionCircuit (bO input target f)
    (computedXorWireMap_involutive input target f adH) (Wn input target f hf)
end
section
open Matrix
open BooleanPrograms
lemma clean_blockXorFiniteCircuit {I J K:Type} [Fintype I] [Fintype J] [Fintype K] {s:ℕ}
    (f:(I → Bool) → J → Bool) (hf:aj f s):
    ∃ C:Circuit (Zaa (dR I J K)) (Zaa (dR I J K)),
      circuitSize C ≤ 27*Zaa (dR I J K)+62*(Zaa (dR I J K)*(s+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (qe (K:=K) f):Op (Bits (Zaa (dR I J K)))):=by
  have hread:=hp_comp (hp_wire (fun i:I=>Zaf I i)) hf
  have hff:aj (iZ f) s:=by
    convert hp_map hread (Zaf J).symm using 1 <;> first | rfl | omega
  exact clean_computedXorWireCircuit tR rF (iZ f) blockXor_disjoint hff
end
section
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
open Matrix
end
section
end
section
end
section
end
section
end
section
open Matrix
end
section
open Matrix
open scoped ENNReal
end
section
lemma Ak (m:ℕ):m<2^ch m:=by
  have h:=ZeM (by decide:1<2) (m+1)
  unfold ch
  omega
end
section
open Matrix
open scoped ENNReal
end
section
namespace HookContent
attribute [local instance] RandomDimReduction.Channel.HookContent.staticSlotsGridDecEq
end HookContent
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma XJ {ι:Type} (i₀:ι) {q:ℕ} (hq:0 < q) (a:Fin q → ι) (m:ℕ):
    aj (fun x (_:Unit)=>kS (fun j=>x (a j)) (au q m)) (14*q+3):=by
  have h:=hp_comp (xi (hp_wire a) (w4 i₀ q m))
    (yQ (Zaq (⟨0,hq⟩:Fin q)) Zaq Zar)
  convert h using 1 <;> first | rfl | omega
lemma Y6 {ι:Type} (i₀:ι) {q:ℕ} (hq:0 < q) (m t:ℕ) (a:Fin t×Fin q → ι):
    aj (fun x=>qD q m t (fun i j=>x (a (i,j))))
      (3*q+t*(18*q+3)):=by
  induction t with
  | zero=>convert w4 i₀ q 0 using 1 <;> first | rfl | omega
  | succ t ih=>
    have hcond:=XJ i₀ hq (fun j=>a (0,j)) m
    have htail:=ih (fun p=>a (p.1.succ,p.2))
    have h:=Ye hcond (hp_wire (fun j=>a (0,j))) htail
    convert h using 1
    · funext x j
      rw [qD]
      split_ifs <;> rfl
    · simp only [Zan]
      ring
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma WY {I ι:Type} [Fintype I] (i₀:ι) {m:I → ℕ} (hm:∀ i,0 < m i)
    (t Q:ℕ) (hQ:∀ i,ch (m i) ≤ Q) (a:Fin (ng m t) → ι):
    aj (fun x:ι → Bool=> px m t Q (fun j=> x (a j)))
      (Zaa I*Q*(6*Q+t*(18*Q+3))):=by
  have abo (i:I):=Y6 i₀ (qU (hm i)) (m i) t
    (fun p=> a (vE m t i p.1 p.2))
  have abV (i:I):=HZ (qU (hm i)) _ (abo i) (q:=Q)
  have hbound (i:I):3*ch (m i)+t*(18*ch (m i)+3)+3*Q ≤ 6*Q+t*(18*Q+3):=by
    have hmul:=ZbD t (show 18*ch (m i)+3 ≤ 18*Q+3 by have hh:=hQ i;omega)
    have hh:=hQ i
    omega
  have H:=wF (fun (x:ι → Bool) (p:I×Fin Q)=>
    px m t Q (fun j=> x (a j)) p)
    (fun p=> hp_mono (hp_map (abV p.1) (fun _:Unit=> p.2)) (hbound p.1))
  convert H using 1 <;> simp only [ZaL,Zan]
end
section
lemma implementationChoice_card (n:ℕ):Zaa (aE n)=n*n+n:=by
  simp only [aE,HookGrid,Zck,ZaL,Zan]
end
section
open Matrix
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma WH {v n:ℕ} (C:Circuit v v) (hn:n ≤ v):
    circuitSize (oZ C hn)=circuitSize C:=rfl
lemma VY {v n:ℕ} (C:Circuit v v) (hn:n ≤ v):
    inputEmbedding (oZ C hn)=inputEmbedding C*aa (aZ n v hn):=by
  rw [w_ C,w_,inclusion_mul_inclusion]
  congr 1
  apply ZbT
  intro x
  funext i
  change (if hi:i.val < n then x ⟨i.val,hi⟩ else false)=
    (if hi:i.val < v then aZ n v hn x ⟨i.val,hi⟩ else false)
  by_cases hv:i.val < v
  · simp only [dif_pos hv,aZ,Zas]
  · have hh:¬i.val < n:=by omega
    simp only [dif_neg hv,dif_neg hh]
lemma VZ {v n:ℕ} (C:Circuit v v) (hn:n ≤ v)
    (U:Op (Bits v)) (V:Op (Bits n))
    (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*U)
    (hV:U*aa (aZ n v hn)=aa (aZ n v hn)*V):
    circuitUnitary (oZ C hn)*inputEmbedding (oZ C hn)=
      inputEmbedding (oZ C hn)*V:=by
  rw [VY]
  change circuitUnitary C*(inputEmbedding C*aa (aZ n v hn))=_
  rw [← Zad,hC,Zad,hV,← Zad]
  rfl
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
lemma R1 (n:ℕ):
    aO (1:Zab (Bits n) ℂ)=1:=by
  apply ZaC
  have h:(fun z:Bits 1=> if z 0 then (1:Zab (Bits n) ℂ) else 1)=fun _=> 1:=by
    funext z;split <;> rfl
  dsimp only [aO]
  rw [h]
  exact sn 1 n
lemma R2 {n:ℕ} (U V:Zab (Bits n) ℂ):
    aO (U*V)=aO U*aO V:=by
  apply ZaC
  have h:(fun z:Bits 1=> if z 0 then U*V else 1)=
      fun z=> (if z 0 then U else 1)*(if z 0 then V else 1):=by
    funext z;split <;> simp_all
  dsimp only [aO]
  rw [h,ss]
  rfl
lemma C6 {n:ℕ} (U:Zab (Bits n) ℂ)
    (x y:Bits (1+n)):
    (aO U:Op (Bits (1+n))) x y=
      if x 0=y 0 then
        (if x 0 then (U:Op (Bits n)) (fun j=> x (j.natAdd 1)) (fun j=> y (j.natAdd 1))
          else (1:Op (Bits n)) (fun j=> x (j.natAdd 1)) (fun j=> y (j.natAdd 1))) else 0:=by
  rw [aO,wP]
  have he:(fun i:Fin 1=> x (i.castAdd n))=(fun i:Fin 1=> y (i.castAdd n)) ↔ x 0=y 0:=by
    constructor
    · intro h;exact congrFun h 0
    · intro h;funext i;fin_cases i;exact h
  have hz:(0:Fin 1).castAdd n=(0:Fin (1+n)):=rfl
  simp only [he,hz]
  split_ifs <;> rfl
lemma flagControlledUnitary_fiber {n:ℕ} (U:Zab (Bits n) ℂ) (b:Bool):
    (aO U:Op (Bits (1+n)))*aa (ag (b:=n) (fun _:Fin 1=> b))=
      aa (ag (b:=n) (fun _:Fin 1=> b))*
        (if b then (U:Op (Bits n)) else 1):=by
  have he:=xD
    (fun z:Bits 1=> if z 0 then U else 1) (fun _:Fin 1=> b)
  cases b
  · simp only [Zbf,if_false] at he ⊢
    change (aO U:Op (Bits (1+n)))*aa (ag (b:=n) (fun _:Fin 1=> false))=
      aa (ag (b:=n) (fun _:Fin 1=> false))*(1:Op (Bits n))
    convert he using 1 <;> rfl
  · simp only [if_true] at he ⊢
    convert he using 1 <;> rfl
lemma Ic {n:ℕ} (U V:Zab (Bits n) ℂ)
    (δ:ℝ) (hδ:0 ≤ δ) (h:∀ x y,‖(V:Op (Bits n)) x y-(U:Op (Bits n)) x y‖ ≤ δ)
    (x y:Bits (1+n)):
    ‖(aO V:Op (Bits (1+n))) x y-(aO U:Op (Bits (1+n))) x y‖ ≤ δ:=by
  apply D6 _ _ δ hδ
  intro z i j
  by_cases hz:z 0
  · simpa only [if_pos hz] using h i j
  · simpa only [if_neg hz,sub_self,norm_zero] using hδ
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
lemma xV {k w:ℕ} (e:Fin k ↪ Fin w) (j:Fin k):
    fv e (j.natAdd 1)=(e j).natAdd 1:=by
  simp only [fv,Zas,ZaT]
lemma B1 {k w:ℕ} (e:Fin k ↪ Fin w) (j:Fin w):
    (∀ i,fv e i ≠ j.natAdd 1) ↔ ∀ i,e i ≠ j:=by
  constructor
  · intro h i hi
    apply h (i.natAdd 1)
    rw [xV,hi]
  · intro h i
    refine Zao (fun a=> ?_) (fun a=> ?_) i
    · fin_cases a
      intro he
      have hh:=congrArg ZaV he
      change 0=1+j.val at hh
      omega
    · rw [xV]
      intro he
      apply h a
      apply Zak
      have hh:=congrArg ZaV he
      simp only [Zdr] at hh
      omega
lemma MH {k w:ℕ} (e:Fin k ↪ Fin w) (x y:Bits (1+w)):
    (fun t:aS (fv e)=> x t.val)=
      (fun t:aS (fv e)=> y t.val) ↔
    (fun t:aS e=> x (t.val.natAdd 1))=(fun t:aS e=> y (t.val.natAdd 1)):=by
  constructor
  · intro h
    funext t
    exact congrFun h ⟨t.val.natAdd 1,(B1 e t.val).mpr t.property⟩
  · intro h
    funext t
    have hne:t.val ≠ 0:=by simpa only [Vg] using Zbg (t.property 0)
    have ht:1 ≤ t.val.val:=by
      by_contra hh
      have he:t.val=0:=Zak (by change t.val.val=0;omega)
      exact hne he
    let j:Fin w:=⟨t.val.val-1,by have:=t.val.isLt;omega⟩
    have hj:j.natAdd 1=t.val:=Zak (by dsimp only [j];simp only [Zdr];omega)
    have hp:∀ i,e i ≠ j:=(B1 e j).mp (by rw [hj];exact t.property)
    simpa only [hj] using congrFun h ⟨j,hp⟩
lemma Up {k w:ℕ} (e:Fin k ↪ Fin w)
    (U:Zab (Bits k) ℂ):
    aO (c6 e U)=
      c6 (fv e) (aO U):=by
  apply ZaC
  ext x y
  change (aO (c6 e U):Op (Bits (1+w))) x y=
    aP (fv e) (aO U:Op (Bits (1+k))) x y
  rw [C6,jb]
  simp only [MH]
  rw [C6]
  have hz:(fun i=> x (fv e i)) 0=x 0:=rfl
  have hz':(fun i=> y (fv e i)) 0=y 0:=rfl
  simp only [hz,hz',xV]
  change (if x 0=y 0 then
      (if x 0 then aP e (U:Op (Bits k)) (fun j=> x (j.natAdd 1)) (fun j=> y (j.natAdd 1))
      else (1:Op (Bits w)) (fun j=> x (j.natAdd 1)) (fun j=> y (j.natAdd 1))) else 0)=_
  rw [jb]
  have h1:=congrArg (fun M:Op (Bits w)=> M (fun j=> x (j.natAdd 1)) (fun j=> y (j.natAdd 1)))
    (vr e)
  rw [jb] at h1
  rw [← h1]
  have hfx:(fun j:Fin k=> x (fv e (j.natAdd 1)))=(fun j=> x ((e j).natAdd 1)):=by
    funext j;rw [xV]
  have hfy:(fun j:Fin k=> y (fv e (j.natAdd 1)))=(fun j=> y ((e j).natAdd 1)):=by
    funext j;rw [xV]
  rw [hfx,hfy]
  split_ifs <;> rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Wq (w:ℕ):pA ([]:List (Gate w))=1:=by
  apply ZaC;rfl
lemma Vc {w:ℕ} (g:Gate w) (gs:List (Gate w)):
    pA (g::gs)=pA gs*r7 g:=by
  apply ZaC
  change gs.foldl (fun U g=> gateMatrix g*U) (gateMatrix g*1)=
    gs.foldl (fun U g=> gateMatrix g*U) 1*gateMatrix g
  rw [pU,ZaO]
lemma Jh {w:ℕ} (g:Gate w):
    ∃ (k:ℕ) (e:Fin k ↪ Fin w) (U:Zab (Bits k) ℂ),
      1 ≤ k ∧ k ≤ 2 ∧ r7 g=c6 e U:=by
  cases g with
  | one i U=>
    refine ⟨1,vP i,r7 (.one 0 U),le_rfl,by decide,?_⟩
    apply ZaC
    have h:=vd (vP i) (.one 0 U)
    exact h
  | two i j hij U=>
    refine ⟨2,vN i j hij,r7 (.two 0 1 (by decide) U),by decide,le_rfl,?_⟩
    apply ZaC
    have h:=vd (vN i j hij) (.two 0 1 (by decide) U)
    exact h
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
lemma Wy {w:ℕ} (g:Gate w):
    ∃ C:Circuit (1+w) (1+w),circuitSize C ≤ 1+w+80000 ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (aO (r7 g):Op (Bits (1+w))):=by
  obtain ⟨k,e,U,hk,hk2,hg⟩:=Jh g
  obtain ⟨C,hs,ho,hc,-⟩:=exists_unitaryCircuit (by omega:0 < 1+k) (aO U)
  have hb:1+k+(267*(1+k)+195)*((2^(1+k))^2+2^(1+k)) ≤ 80000:=by
    interval_cases k <;> norm_num
  refine ⟨cS C (fv e),?_,fun _=> rfl,?_⟩
  · rw [wQ]
    omega
  · rw [hg,Up]
    exact selectedCircuit_clean C (fv e) _ hc
lemma Se {w:ℕ} (gs:List (Gate w)):
    ∃ C:Circuit (1+w) (1+w),circuitSize C ≤ 1+w+gs.length*(1+w+80000) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (aO (pA gs):Op (Bits (1+w))):=by
  induction gs with
  | nil=>
    refine ⟨gX [],by simp only [circuitSize,Zbp,Nat.zero_mul,ZbG];rfl,
      fun _=> rfl,?_⟩
    rw [Wq,R1]
    change (1:Op (Bits (1+w)))*inputEmbedding (gX [])=inputEmbedding (gX [])*1
    rw [ZaF,ZaO]
  | cons g gs ih=>
    obtain ⟨D,hd,hod,hcd⟩:=Wy g
    obtain ⟨C,hc,hoc,hcc⟩:=ih
    refine ⟨b8 D C,?_,wE D C hod hoc,?_⟩
    · rw [wN,ZaD,Nat.succ_mul]
      omega
    · rw [Vc,R2]
      exact composeCircuit_clean_intertwines D C hod _ _ hcd hcc
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma XT {n v:ℕ} (hn:n ≤ v) (b:Bits 1):
    aa (aZ (1+n) (1+v) (by omega))*
      aa (ag (b:=n) b)=
      aa (ag (b:=v) b)*aa (aZ n v hn):=by
  rw [inclusion_mul_inclusion,inclusion_mul_inclusion]
  congr 1
  apply ZbT
  intro x
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i
  · fin_cases j
    change (if hi:0 < 1+n then ag b x ⟨0,hi⟩ else false)=b 0
    rw [dif_pos (by omega:0 < 1+n)]
    exact congrFun (b4 (b:=n) b x) 0
  · change (if hi:(j.natAdd 1).val < 1+n then
        ag b x ⟨(j.natAdd 1).val,hi⟩ else false)=
      ag b (aZ n v hn x) (j.natAdd 1)
    have hrs:=congrFun (b3 (b:=v) b (aZ n v hn x)) j
    rw [hrs]
    by_cases hj:j.val < n
    · have h1:(j.natAdd 1).val < 1+n:=by simp only [Zdr];omega
      simp only [dif_pos h1,aZ,Zas,dif_pos hj]
      have he:(⟨(j.natAdd 1).val,h1⟩:Fin (1+n))=(⟨j.val,hj⟩:Fin n).natAdd 1:=Zak rfl
      rw [he]
      exact congrFun (b3 (b:=n) b x) ⟨j.val,hj⟩
    · have h1:¬(j.natAdd 1).val < 1+n:=by simp only [Zdr];omega
      simp only [dif_neg h1,aZ,Zas,dif_neg hj]
lemma GX {n v:ℕ} (hn:n ≤ v)
    (U:Zab (Bits v) ℂ) (V:Zab (Bits n) ℂ)
    (hUV:(U:Op (Bits v))*aa (aZ n v hn)=
      aa (aZ n v hn)*(V:Op (Bits n))):
    (aO U:Op (Bits (1+v)))*aa (aZ (1+n) (1+v) (by omega))=
      aa (aZ (1+n) (1+v) (by omega))*(aO V:Op (Bits (1+n))):=by
  apply O8
  intro z
  let J:=aa (aZ (1+n) (1+v) (by omega))
  let j:=aa (aZ n v hn)
  let En:=aa (ag (b:=n) z)
  let Ev:=aa (ag (b:=v) z)
  have hJ:J*En=Ev*j:=XT hn z
  have hb (b:Bits 1):b=fun _=> b 0:=by funext i;fin_cases i;rfl
  have hU:(aO U:Op (Bits (1+v)))*Ev=
      Ev*(if z 0 then (U:Op (Bits v)) else 1):=by
    dsimp only [Ev]
    rw [hb z]
    exact flagControlledUnitary_fiber U (z 0)
  have hV:(aO V:Op (Bits (1+n)))*En=
      En*(if z 0 then (V:Op (Bits n)) else 1):=by
    dsimp only [En]
    rw [hb z]
    exact flagControlledUnitary_fiber V (z 0)
  have hmid:(if z 0 then (U:Op (Bits v)) else 1)*j=
      j*(if z 0 then (V:Op (Bits n)) else 1):=by
    split
    · exact hUV
    · rw [ZaF,ZaO]
  change ((aO U:Op (Bits (1+v)))*J)*En=
    (J*(aO V:Op (Bits (1+n))))*En
  rw [Zad,hJ,← Zad,hU,Zad,hmid,
    ← Zad,← hJ,Zad,← hV,← Zad]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma U2 {n m:ℕ} (C:Circuit n m):
    inputEmbedding C=aa (aZ n C.wires C.input_fits):=by
  rw [w_]
  rfl
lemma TF {n:ℕ} (C:Circuit n n)
    (V:Zab (Bits n) ℂ)
    (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits n))):
    ∃ D:Circuit (1+n) (1+n),
      circuitSize D ≤ (circuitSize C+1)*(circuitSize C+80002) ∧
      (∀ i,(D.output i).val=i.val) ∧
      circuitUnitary D*inputEmbedding D=inputEmbedding D*
        (aO V:Op (Bits (1+n))):=by
  obtain ⟨D,yu,hout,xZ⟩:=Se C.gates
  let U:=pA C.gates
  have hUV:(U:Op (Bits C.wires))*aa (aZ n C.wires C.input_fits)=
      aa (aZ n C.wires C.input_fits)*(V:Op (Bits n)):=by
    rw [← U2 C]
    exact hC
  have hsmall:=GX C.input_fits U V hUV
  have hn:1+n ≤ 1+C.wires:=by have:=C.input_fits;omega
  refine ⟨oZ D hn,?_,fun _=> rfl,?_⟩
  · rw [WH]
    apply yu.trans
    dsimp only [circuitSize]
    nlinarith
  · exact VZ D hn _ _ xZ hsmall
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
lemma Ip {n s:ℕ} (U:Zab (Bits n) ℂ) (δ:ℝ)
    (hδ:0 ≤ δ)
    (h:∃ (V:Zab (Bits n) ℂ) (C:Circuit n n),circuitSize C ≤ s ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits n)) ∧
      ∀ x y,‖(V:Op (Bits n)) x y-(U:Op (Bits n)) x y‖ ≤ δ):
    ∃ (V:Zab (Bits (1+n)) ℂ) (C:Circuit (1+n) (1+n)),
      circuitSize C ≤ (s+1)*(s+80002) ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (1+n))) ∧
      ∀ x y,‖(V:Op (Bits (1+n))) x y-(aO U:Op (Bits (1+n))) x y‖ ≤ δ:=by
  obtain ⟨V,C,yu,xZ,Lr⟩:=h
  obtain ⟨D,hd,ho,hc⟩:=TF C V xZ
  refine ⟨aO V,D,hd.trans ?_,ho,hc,?_⟩
  · exact Zdf (by omega) (by omega)
  · exact Ic U V δ hδ Lr
lemma G7 (B q r:ℕ) (hB:0 < B) (hq:0 < q):
    ∃ (V:Zab (Bits (1+a2 B q)) ℂ)
      (C:Circuit (1+a2 B q) (1+a2 B q)),
      circuitSize C ≤ (fF B q r+1)*(fF B q r+80002) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (1+a2 B q))) ∧
      ∀ x y,‖(V:Op (Bits (1+a2 B q))) x y-
        (aO (nS B q hB):Op (Bits (1+a2 B q))) x y‖ ≤
          ((2:ℝ)^r)⁻¹:=by
  apply Ip _ _ (by positivity)
  obtain ⟨V,C,yu,hout,xZ,Zu⟩:=LI B q r hB hq
  exact ⟨V,C,yu,xZ,Zu⟩
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma TD (n q r:ℕ) (hq:0 < q):
    ∃ (V:Zab (Bits (cw n q)) ℂ)
      (C:Circuit (cw n q) (cw n q)),
      circuitSize C ≤ cw n q+
        (fF (n+1) q r+1)*(fF (n+1) q r+80002) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (cw n q))) ∧
      ∀ x y,‖(V:Op (Bits (cw n q))) x y-
        (i2 n q:Op (Bits (cw n q))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  apply exists_cleanLiftApproximation _ _ _ (by positivity)
  exact G7 (n+1) q r (by omega) hq
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Tt (m:ℕ) (hm:2 ≤ m):
    ∃ C:Circuit (4*qubits m) (4*qubits m),
      circuitSize C ≤ 4*m+(1068*m+195)*((2*m)^8+(2*m)^4) ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*(ie m:Op (Bits (4*qubits m)))) ∧
      ∀ X:Op (Bits (4*qubits m)),circuitChannel C X=
        (ie m:Op (Bits (4*qubits m)))*X*(ie m:Op (Bits (4*qubits m)))ᴴ:=
  exists_fourCoordinateUnitaryCircuit m hm (ie m)
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Ol (n m:ℕ) (hm:n ≤ m) (i:Adjacent n):
    ∃ C:Circuit (n*2*qubits m) (n*2*qubits m),
      circuitSize C ≤ iU n m ∧ (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(oA n m i:Op (Bits (n*2*qubits m))):=by
  have hn:2 ≤ n:=by have:=i.property;omega
  obtain ⟨D,hs,ho,hc,-⟩:=Tt m (by omega)
  refine ⟨cS D (fO (qubits m) i),?_,fun _=> rfl,?_⟩
  · rw [wQ]
    unfold iU
    omega
  · exact selectedCircuit_clean D (fO (qubits m) i) _ hc
lemma Vr (n m:ℕ) (hm:n ≤ m) (ws:List (Adjacent n)):
    ∃ C:Circuit (n*2*qubits m) (n*2*qubits m),
      circuitSize C ≤ n*2*qubits m+ws.length*iU n m ∧
      (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(od n m ws:Op (Bits (n*2*qubits m))):=by
  obtain ⟨C,hs,ho,hc⟩:=yc (ws.map (oA n m))
    (iU n m) (by
      intro U hU
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hU
      exact Ol n m hm i)
  exact ⟨C,by simpa only [ZcQ] using hs,ho,hc⟩
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma TC (n m:ℕ) (hm:n+1 ≤ m) (ws:List (Adjacent (n+1))):
    ∃ C:Circuit (cw n (qubits m)) (cw n (qubits m)),
      circuitSize C ≤ cw n (qubits m)+(n+1)*2*qubits m+
        ws.length*iU (n+1) m ∧
      (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (i1 n m ws:Op (Bits (cw n (qubits m)))):=by
  obtain ⟨C,hs,ho,hc⟩:=Vr (n+1) m hm ws
  refine ⟨cS C (uQ n m),?_,fun _=> rfl,?_⟩
  · rw [wQ]
    omega
  · exact selectedCircuit_clean C (uQ n m) _ hc
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Z5 {ι:Type} (i₀:ι) {q:ℕ} (a b x:Fin q → ι):
    aj (fun v=> wy (fun j=> v (a j)) (fun j=> v (b j)) (fun j=> v (x j)))
      (q*(12*q+14)):=by
  apply x8
  intro j
  have heA:=Lq i₀ x a
  have heB:=Lq i₀ x b
  have ha:=hp_wire (fun _:Unit=> a j)
  have hb:=hp_wire (fun _:Unit=> b j)
  have hx:=hp_wire (fun _:Unit=> x j)
  have ht:=wH heB ha hx
  have hh:=wH heA hb ht
  convert hh using 1 <;> first | rfl | omega
lemma U5 {ι:Type} {q sa sb sx:ℕ} (hq:0 < q)
    {a b x:(ι → Bool) → Fin q → Bool}
    (ha:aj a sa) (hb:aj b sb) (hx:aj x sx):
    aj (fun v=> wy (a v) (b v) (x v)) (sa+sb+sx+q*(12*q+14)):=by
  let i₀:Fin q⊕(Fin q⊕Fin q):=Zaq ⟨0,hq⟩
  have h:=hp_comp (xi ha (xi hb hx))
    (Z5 i₀ Zaq (fun j=> Zar (Zaq j)) (fun j=> Zar (Zar j)))
  convert h using 1 <;> first | rfl | omega
end BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Zs (n q:ℕ) (hq:0 < q):
    aj (oM n q) (pY n q):=by
  unfold pY
  apply x8
  intro i
  refine Zao (fun i=> ?_) (fun j=> ?_) i
  · obtain ⟨⟨a,j⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin q ≃ _).surjective i
    let i₀:Fin (n*q+q):=(⟨0,hq⟩:Fin q).natAdd (n*q)
    have ha:aj (mS n q) 0:=hp_wire (fun j:Fin q=> j.natAdd (n*q))
    have hb:=w4 i₀ q n
    have hx:aj (fun v=> oN n q v a) 0:=
      hp_wire (fun j:Fin q=> (finProdFinEquiv (a,j)).castAdd q)
    have hs:=U5 hq ha hb hx
    have hh:=hp_map hs (fun _:Unit=> j)
    convert hh using 1
    · funext v u
      simp only [oM,ZaS,Zah]
      rfl
    · omega
  · have hh:=hp_wire (fun _:Unit=> j.natAdd (n*q))
    apply hp_mono (f:=fun v (_:Unit)=> oM n q v (j.natAdd (n*q)))
      (by convert hh using 1;funext v u;simp only [oM,ZaT,mS,ZbR])
    omega
lemma Vv (n q:ℕ) (hq:0 < q):
    ∃ C:Circuit (n*q+q) (n*q+q),
      circuitSize C ≤ 27*(n*q+q)+62*pY n q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (nK n q):Op (Bits (n*q+q))):=by
  exact clean_booleanInvolutionCircuit (oM n q) (t9 n q) (Zs n q hq)
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma hp_predicate_congr {ι:Type} {P Q:(ι → Bool) → Prop} {s:ℕ}
    (h:∀ x,P x ↔ Q x) (hp:aA P s):aA Q s:=by
  have he:(fun x (_:Unit)=> fc (Q x))=(fun x (_:Unit)=> fc (P x)):=by
    funext x u
    exact congrArg fc (propext (h x).symm)
  change aj (fun x (_:Unit)=> fc (Q x)) s
  rw [he]
  exact hp
lemma HY {ι:Type} (i₀:ι) (P:Prop):
    aA (fun _:ι → Bool=> P) 3:=hp_const i₀ (fc P)
lemma hp_predicate_not {ι:Type} {P:(ι → Bool) → Prop} {s:ℕ}
    (h:aA P s):aA (fun x=> ¬P x) (s+1):=by
  convert hp_neg h using 1
  funext x u
  by_cases hp:P x <;> simp [fc,hp]
lemma hp_predicate_and {ι:Type} {P Q:(ι → Bool) → Prop} {s t:ℕ}
    (hP:aA P s) (hQ:aA Q t):
    aA (fun x=> P x ∧ Q x) (s+t+1):=by
  convert hp_mul hP hQ using 1
  funext x u
  by_cases hp:P x <;> by_cases hq:Q x <;> simp [fc,hp,hq] <;> decide
lemma Zn {ι:Type} {P Q:(ι → Bool) → Prop} {s t:ℕ}
    (hP:aA P s) (hQ:aA Q t):
    aA (fun x=> P x ∨ Q x) (s+t+4):=by
  have h:=hp_predicate_not (hp_predicate_and (hp_predicate_not hP) (hp_predicate_not hQ))
  have h':aA (fun x=> ¬(¬P x ∧ ¬Q x)) (s+t+4):=by
    convert h using 1 <;> omega
  exact hp_predicate_congr (P:=fun x=> ¬(¬P x ∧ ¬Q x)) (by intro x;tauto) h'
lemma MA {ι:Type} {P Q:(ι → Bool) → Prop} {s t:ℕ}
    (hP:aA P s) (hQ:aA Q t):
    aA (fun x=> P x → Q x) (s+t+5):=by
  have h:=Zn (hp_predicate_not hP) hQ
  have h':aA (fun x=> ¬P x ∨ Q x) (s+t+5):=by
    convert h using 1 <;> omega
  exact hp_predicate_congr (P:=fun x=> ¬P x ∨ Q x) (by intro x;tauto) h'
lemma xR {ι κ:Type} [Fintype κ] (i₀:ι)
    {P:(ι → Bool) → κ → Prop} {s:ℕ} (h:∀ j,aA (fun x=> P x j) s):
    aA (fun x=> ∀ j,P x j) (Zaa κ*(s+1)+3):=by
  let e:=Zaf κ
  have hh:=aam i₀ (fun x (j:Fin (Zaa κ))=> fc (P x (e.symm j))) (fun j=> h (e.symm j))
  convert hh using 1
  funext x u
  apply Bool.eq_iff_iff.mpr
  rw [eC]
  constructor
  · intro hx
    apply (vK ZbI _).mpr
    intro j _
    exact (eC _).mpr (hx (e.symm j))
  · intro hx j
    have hh:=(vK ZbI _).mp hx (e j) (Zat _)
    have hh':P x (e.symm (e j)):=(eC _).mp hh
    simpa only [e.symm_apply_apply] using hh'
lemma XH {ι κ:Type} [Fintype κ] (i₀:ι)
    {P:(ι → Bool) → κ → Prop} {s:ℕ} (h:∀ j,aA (fun x=> P x j) s):
    aA (fun x=> ∃ j,P x j) (Zaa κ*(s+2)+4):=by
  have hh:=hp_predicate_not (xR i₀ (fun j=> hp_predicate_not (h j)))
  have hh':aA (fun x=> ¬∀ j,¬P x j) (Zaa κ*(s+2)+4):=by
    convert hh using 1 <;> omega
  exact hp_predicate_congr (P:=fun x=> ¬∀ j,¬P x j) (by intro x;push_neg;rfl) hh'
lemma yW {ι:Type} (i:ι):aA (fun x=> x i=true) 0:=by
  convert hp_wire (fun _:Unit=> i) using 1
  funext x u
  apply Bool.eq_iff_iff.mpr
  exact eC _
lemma Ee {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aA (fun x=> (fun j=> x (a j))=(fun j=> x (b j))) (6*q+3):=by
  convert Lq i₀ a b using 1
  funext x u
  apply Bool.eq_iff_iff.mpr
  exact (eC _).trans (kR _ _).symm
lemma xF {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aA (fun x=> af (fun j=> x (a j)) < af (fun j=> x (b j))) (11*q+3):=by
  convert yQ i₀ a b using 1
  funext x u
  apply Bool.eq_iff_iff.mpr
  exact (eC _).trans (xb _ _).symm
end BooleanPrograms
end
section
namespace BooleanPrograms
lemma yq {ι:Type} {q sa sb:ℕ} (hq:0 < q)
    {a b:(ι → Bool) → Fin q → Bool} (ha:aj a sa) (hb:aj b sb):
    aA (fun x=> a x=b x) (sa+sb+(6*q+3)):=by
  let i₀:Fin q⊕Fin q:=Zaq ⟨0,hq⟩
  have h:=hp_comp (xi ha hb) (Ee i₀ Zaq Zar)
  convert h using 1 <;> rfl
lemma Lo {ι:Type} {q sa sb:ℕ} (hq:0 < q)
    {a b:(ι → Bool) → Fin q → Bool} (ha:aj a sa) (hb:aj b sb):
    aA (fun x=> af (a x)<af (b x)) (sa+sb+(11*q+3)):=by
  let i₀:Fin q⊕Fin q:=Zaq ⟨0,hq⟩
  have h:=hp_comp (xi ha hb) (xF i₀ Zaq Zar)
  convert h using 1 <;> rfl
lemma DI {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aA (fun x=> af (fun j=> x (a j))=af (fun j=> x (b j))) (6*q+3):=
  hp_predicate_congr (fun x=> (jV q).eq_iff.symm) (Ee i₀ a b)
lemma M_ {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aA (fun x=> af (fun j=> x (a j)) ≤ af (fun j=> x (b j))) (11*q+4):=
  hp_predicate_congr (by intro x;omega) (hp_predicate_not (xF i₀ b a))
lemma DJ {ι:Type} (i₀:ι) {q:ℕ} (hq:0 < q)
    (a:Fin q → ι) (B:ℕ) (hB:B < 2^q):
    aA (fun x=> af (fun j=> x (a j)) < B) (14*q+3):=by
  have ha:=hp_wire a
  have hb:=w4 i₀ q B
  have hh:=Lo hq ha hb
  have hh':aA (fun x=> af (fun j=> x (a j))<af (au q B)) (14*q+3):=by
    convert hh using 1 <;> first | rfl | omega
  exact hp_predicate_congr (by intro x;rw [bL hB]) hh'
lemma DK {ι:Type} (i₀:ι) {q:ℕ} (hq:0 < q)
    (a:Fin q → ι) (B:ℕ) (hB:B < 2^q):
    aA (fun x=> af (fun j=> x (a j))=B) (9*q+3):=by
  have ha:=hp_wire a
  have hb:=w4 i₀ q B
  have hh:=yq hq ha hb
  have hh':aA (fun x=> (fun j=> x (a j))=au q B) (9*q+3):=by
    convert hh using 1 <;> first | rfl | omega
  apply hp_predicate_congr (P:=fun x=> (fun j=> x (a j))=au q B) _ hh'
  intro x
  rw [← (jV q).eq_iff,bL hB]
end BooleanPrograms
end
section
open BooleanPrograms
lemma hp_conditionalInvolution {n sp sf:ℕ} (f:Bits n → Bits n) (P:Bits n → Prop)
    (hp:aA P sp) (hf:aj f sf):
    aj (lq f P) (n*(sp+sf+4)):=by
  apply x8
  intro i
  have hdata:=hp_map hf (fun _:Unit=> i)
  have hid:=hp_wire (fun _:Unit=> i)
  have hh:=wH hp hdata hid
  convert hh using 1
  · funext x u
    by_cases hx:P x <;> simp [lq,fc,hx,ZbR]
end
section
open BooleanPrograms
lemma Wm {ι:Type} (i₀:ι) {w:ℕ} (b:Bits w):
    aj (fun _:ι → Bool=> b) (3*w):=by
  have h:=x8 (fun _:ι → Bool=> b) (fun j=> hp_const i₀ (b j))
  convert h using 1 <;> omega
lemma S2 {w v:ℕ} (e:Fin w ↪ Fin v) (a b:Bits w) (x:Bits v) (j:Fin w):
    fT e (Zbv a b) x (e j)=
      if fc ((fun i=> x (e i))=a) then b j
      else if fc ((fun i=> x (e i))=b) then a j else x (e j):=by
  rw [mI]
  by_cases ha:(fun i=> x (e i))=a
  · rw [ha,ZdG]
    exact (if_pos ((eC (a=a)).mpr rfl)).symm
  · by_cases hb:(fun i=> x (e i))=b
    · rw [hb,Zec]
      have hba:b≠a:=fun h=> ha (hb.trans h)
      have hna:¬fc (b=a)=true:=fun h=> hba ((eC _).mp h)
      simp only [if_neg hna,if_pos ((eC (b=b)).mpr rfl),if_pos ((eC True).mpr True.intro)]
    · rw [ZcY ha hb]
      have hna:¬fc ((fun i=> x (e i))=a)=true:=fun h=> ha ((eC _).mp h)
      have hnb:¬fc ((fun i=> x (e i))=b)=true:=fun h=> hb ((eC _).mp h)
      simp only [if_neg hna,if_neg hnb]
lemma Zo {w v:ℕ} (e:Fin w ↪ Fin v) (hw:0 < w) (a b:Bits w):
    aj (fT e (Zbv a b)) (v*(18*w+20)):=by
  let i₀:Fin v:=e ⟨0,hw⟩
  have he:=hp_wire e
  have hA:aA (fun x=> (fun j=> x (e j))=a) (9*w+3):=by
    have h:=yq hw he (Wm i₀ a)
    convert h using 1 <;> first | rfl | omega
  have hB:aA (fun x=> (fun j=> x (e j))=b) (9*w+3):=by
    have h:=yq hw he (Wm i₀ b)
    convert h using 1 <;> first | rfl | omega
  apply x8
  intro i
  by_cases hi:∃ j,e j=i
  · obtain ⟨j,rfl⟩:=hi
    have ha:=hp_const i₀ (a j)
    have hb:=hp_const i₀ (b j)
    have hx:=hp_wire (fun _:Unit=> e j)
    have hinner:=wH hB ha hx
    have houter:=wH hA hb hinner
    convert houter using 1
    · funext x u
      exact S2 e a b x j
    · omega
  · have hn:∀ j,e j≠i:=by simpa only [not_exists] using hi
    have hx:=hp_wire (fun _:Unit=> i)
    have hh:aj (fun x (_:Unit)=> fT e (Zbv a b) x i) 0:=by
      convert hx using 1
      funext x u
      exact nW e _ x ⟨i,hn⟩
    exact hp_mono hh (by omega)
end
section
lemma packInductionBits_tag (n m:ℕ) (outer inner:Bool) (old:Bits (kK n (qubits m)))
    (ctrl label:Bits (nA n)) (cand:Bits (ay (n+1)))
    (last:Bits (qubits m+qubits m)):
    (fun j=> ft n m outer inner old ctrl label cand last (gQ n m j))=
      kp n outer inner cand:=by
  funext j
  obtain ⟨t,rfl⟩:=(mJ n).surjective j
  simp only [gQ,Zbz,ZbB,Zah]
  rw [lY]
  rcases t with t|(t|t) <;>
    simp [nX,jH,kp,mJ,
      ag,cn]
lemma Kh (n m:ℕ) (x y:Bits (aq n m))
    (aaZ:(fun j=> x (gQ n m j))=(fun j=> y (gQ n m j)))
    (hold:∀ j,x (rW n m j)=y (rW n m j))
    (hctrl:∀ j,x (l0 n m j)=y (l0 n m j))
    (Ph:∀ j,x (m9 n m j)=y (m9 n m j))
    (hlast:∀ j,x (kN n m j)=y (kN n m j)):x=y:=by
  funext j
  obtain ⟨t,rfl⟩:=(kD n m).surjective j
  rcases t with o|(old|(inner|((a|b)|(c|d))))
  · have h:=congrFun aaZ (mJ n (.inl o))
    simpa only [gQ,Zbz,ZbB,Zah,
      nX,Zas,Zbt] using h
  · exact hold old
  · have h:=congrFun aaZ (mJ n (.inr (.inl inner)))
    simpa only [gQ,Zbz,ZbB,Zah,
      nX,Zas,Zbt,ZaP] using h
  · exact hctrl a
  · have h:=congrFun aaZ (mJ n (.inr (.inr b)))
    simpa only [gQ,Zbz,ZbB,Zah,
      nX,Zas,Zbt,ZaP] using h
  · exact Ph c
  · exact hlast d
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma LN {n:ℕ} (lam:YoungDiagram) (f:Fin n → ℕ×ℕ)
    (hf:Zcd f) (aaI:Finset.univ.image f=lam.cells)
    (aaN:∀ i j,f i ≤ f j → i ≤ j):
    ∃ T:YoungTableau n,T.val=f ∧ tableauShape T=lam:=by
  let T:YoungTableau n:=⟨f,hf,by
    intro m hm b a hab hb
    obtain ⟨j,hj,hjb⟩:=hb
    have hb':b∈lam.cells:=by rw [← aaI];exact Finset.mem_image.mpr ⟨j,Zat _,hjb⟩
    have ha:a∈lam.cells:=lam.isLowerSet hab hb'
    rw [← aaI] at ha
    obtain ⟨i,hi,hia⟩:=Finset.mem_image.mp ha
    refine ⟨i,?_,hia⟩
    have ho:i ≤ j:=aaN i j (by simpa only [hia,hjb] using hab)
    exact lt_of_le_of_lt ho hj⟩
  refine ⟨T,rfl,?_⟩
  apply ZcH
  exact aaI
lemma OM (lam:YoungDiagram) (f:Fin lam.cells.card → ℕ×ℕ):
    (∃ T:SYT lam,T.val.val=f) ↔
      Zcd f ∧ Finset.univ.image f=lam.cells ∧ (∀ i j,f i ≤ f j → i ≤ j):=by
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨T.val.property.1,congrArg YoungDiagram.cells T.property,uS T.val⟩
  · rintro ⟨hi,hr,ho⟩
    obtain ⟨T,hf,hs⟩:=LN lam f hi hr ho
    exact ⟨⟨T,hs⟩,hf⟩
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
lemma Zi {n B:ℕ} (lam:YoungDiagram) (hB:lam.cells.card ≤ B)
    (f:Fin n → ℕ×ℕ):
    r3 n B f (diagramHookGrid B lam) ↔
      Zcd f ∧ Finset.univ.image f=lam.cells ∧ (∀ i j,f i ≤ f j → i ≤ j):=by
  constructor
  · rintro ⟨hb,hi,ho,hg⟩
    refine ⟨hi,?_,ho⟩
    ext c
    constructor
    · rintro hc
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hc
      let t:HookGrid B:=(⟨(f i).1,(hb i).1⟩,⟨(f i).2,(hb i).2⟩)
      have hh:=(hg t).mpr ⟨i,rfl⟩
      exact of_decide_eq_true hh
    · intro hc
      let t:HookGrid B:=(⟨c.1,(youngCell_row_lt_card lam c hc).trans_le hB⟩,
        ⟨c.2,(youngCell_col_lt_card lam c hc).trans_le hB⟩)
      have hh:diagramHookGrid B lam t=true:=decide_eq_true hc
      obtain ⟨i,hi⟩:=(hg t).mp hh
      exact Finset.mem_image.mpr ⟨i,Zat _,hi⟩
  · rintro ⟨hi,hr,ho⟩
    have hmem (i:Fin n):f i∈lam.cells:=by rw [← hr];exact Finset.mem_image.mpr ⟨i,Zat _,rfl⟩
    refine ⟨fun i=> ⟨(youngCell_row_lt_card lam _ (hmem i)).trans_le hB,
      (youngCell_col_lt_card lam _ (hmem i)).trans_le hB⟩,hi,ho,?_⟩
    intro c
    change decide ((c.1.val,c.2.val)∈lam.cells)=true ↔ ∃ i,f i=(c.1.val,c.2.val)
    rw [decide_eq_true_eq,← hr]
    simp only [Finset.mem_image,Zat,true_and]
lemma RJ {lam:YoungDiagram} {B:ℕ} (hB:lam.cells.card ≤ B)
    (f:Fin lam.cells.card → ℕ×ℕ):
    r3 lam.cells.card B f (diagramHookGrid B lam) ↔ ∃ T:SYT lam,T.val.val=f:=by
  rw [Zi lam hB,OM]
lemma JA {n B:ℕ} (lam:Shape n) (hB:n ≤ B) (f:Fin n → ℕ×ℕ):
    r3 n B f (diagramHookGrid B lam.val) ↔
      ∃ T:SYT lam.val,(dc lam.property.1 T.val).val=f:=by
  obtain ⟨lam,hn,hd⟩:=lam
  subst n
  exact RJ hB f
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma Pv (n q:ℕ) (x:Bits (n*(q+q))):
    sw n q (jf n q x)=x:=by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin (q+q) ≃ _).surjective j
  simp only [sw,Zah]
  refine Zao (fun b=> ?_) (fun b=> ?_) b
  · simp only [eh,ZaS,jf,au]
    exact k1 (fun j:Fin q=> x (finProdFinEquiv (i,j.castAdd q))) b
  · simp only [eh,ZaT,jf,au]
    exact k1 (fun j:Fin q=> x (finProdFinEquiv (i,j.natAdd q))) b
lemma B5 {n q:ℕ} (hq:n ≤ 2^q) (T:YoungTableau n):
    jf n q (bb q T)=T.val:=by
  funext i
  have hr:(fun j:Fin q=> bb q T (finProdFinEquiv (i,j.castAdd q)))=
      au q (T.val i).1:=by
    funext j
    rw [gT]
    simp only [eh,ZaS]
  have hc:(fun j:Fin q=> bb q T (finProdFinEquiv (i,j.natAdd q)))=
      au q (T.val i).2:=by
    funext j
    rw [gT]
    simp only [eh,ZaT]
  unfold jf
  rw [hr,hc,bL ((fj T i).1.trans_le hq),
    bL ((fj T i).2.trans_le hq)]
lemma QH {n q:ℕ} (hq:n ≤ 2^q) (T:YoungTableau n) (x:Bits (n*(q+q))):
    jf n q x=T.val ↔ x=bb q T:=by
  constructor
  · intro h
    have he:=congrArg (sw n q) h
    rw [Pv] at he
    exact he
  · rintro rfl
    exact B5 hq T
end
section
lemma zu (n m:ℕ) (outer inner:Bool) (old:Bits (kK n (qubits m)))
    (ctrl label:Bits (nA n)) (cand:Bits (ay (n+1))) (last:Bits (qubits m+qubits m)):
    ju n m (ft n m outer inner old ctrl label cand last)=old:=by
  funext j
  exact lY n m outer inner old ctrl label cand last (.inr (.inl j))
lemma yO (n m:ℕ) (outer inner:Bool) (old:Bits (kK n (qubits m)))
    (ctrl label:Bits (nA n)) (cand:Bits (ay (n+1))) (last:Bits (qubits m+qubits m)):
    jc n m (ft n m outer inner old ctrl label cand last)=label:=by
  funext j
  exact lY n m outer inner old ctrl label cand last (.inr (.inr (.inr (.inr (.inl j)))))
lemma packInductionBits_last (n m:ℕ) (outer inner:Bool) (old:Bits (kK n (qubits m)))
    (ctrl label:Bits (nA n)) (cand:Bits (ay (n+1))) (last:Bits (qubits m+qubits m)):
    jL n m (ft n m outer inner old ctrl label cand last)=last:=by
  funext j
  exact lY n m outer inner old ctrl label cand last (.inr (.inr (.inr (.inr (.inr j)))))
lemma HO (n m:ℕ) (x:Bits (aq n m))
    (outer inner:Bool) (cand:Bits (ay (n+1)))
    (aaZ:eL n m x=kp n outer inner cand):
    x=ft n m outer inner (ju n m x) (fo n m x)
      (jc n m x) cand (jL n m x):=by
  apply Kh
  · exact aaZ.trans (packInductionBits_tag n m outer inner (ju n m x) (fo n m x) (jc n m x) cand (jL n m x)).symm
  · intro j
    exact (congrFun (zu n m outer inner (ju n m x) (fo n m x) (jc n m x) cand (jL n m x)) j).symm
  · intro j
    exact (congrFun (k9 n m outer inner (ju n m x) (fo n m x) (jc n m x) cand (jL n m x)) j).symm
  · intro j
    exact (congrFun (yO n m outer inner (ju n m x) (fo n m x) (jc n m x) cand (jL n m x)) j).symm
  · intro j
    exact (congrFun (packInductionBits_last n m outer inner (ju n m x) (fo n m x) (jc n m x) cand (jL n m x)) j).symm
end
section
set_option maxHeartbeats 800000
open BooleanPrograms
lemma Wg {ι:Type} {n q:ℕ} (i₀:ι) (row col:Fin n → Fin q → ι) (i j:Fin n):
    aA (fun x=> cR row col x i=cR row col x j) (12*q+7):=by
  have h:=hp_predicate_and (DI i₀ (row i) (row j)) (DI i₀ (col i) (col j))
  have h':aA (fun x=>
    af (fun k=> x (row i k))=af (fun k=> x (row j k)) ∧
    af (fun k=> x (col i k))=af (fun k=> x (col j k))) (12*q+7):=by
    convert h using 1 <;> omega
  exact hp_predicate_congr (by intro x;exact ⟨fun h=> ZaA h.1 h.2,fun h=> ⟨congrArg ZaU h,congrArg Zbb h⟩⟩) h'
lemma Wf {ι:Type} {n q:ℕ} (i₀:ι) (row col:Fin n → Fin q → ι) (i j:Fin n):
    aA (fun x=> cR row col x i ≤ cR row col x j) (22*q+9):=by
  have h:=hp_predicate_and (M_ i₀ (row i) (row j)) (M_ i₀ (col i) (col j))
  convert h using 1 <;> first | rfl | omega
lemma Z9 {ι:Type} {n B q:ℕ} (i₀:ι) (hq:0 < q) (hB:B < 2^q)
    (grid:HookGrid B → ι) (row col:Fin n → Fin q → ι):
    aA (fun x=> r3 n B (cR row col x) (fun c=> x (grid c)))
      (mC n B q):=by
  have hbound:aA (fun x=> ∀ i,
      (cR row col x i).1 < B ∧ (cR row col x i).2 < B) (n*(28*q+8)+3):=by
    have h:=xR i₀ (fun i=> hp_predicate_and
      (DJ i₀ hq (row i) B hB) (DJ i₀ hq (col i) B hB))
    convert h using 1 <;> first | rfl | simp only [Zan];ring
  have hinj:aA (fun x=> Zcd (cR row col x)) (n*n*(12*q+9)+3):=by
    have aak (p:Fin n×Fin n):aA
        (fun x=> cR row col x p.1=cR row col x p.2 → p.1=p.2) (12*q+8):=by
      by_cases he:p.1=p.2
      · apply hp_predicate_congr (P:=fun _:ι → Bool=> True) (by intro x;tauto)
        exact hp_mono (HY i₀ True) (by omega)
      · exact hp_predicate_congr (by intro x;tauto) (hp_predicate_not (Wg i₀ row col p.1 p.2))
    have hall:=xR i₀ aak
    have abN:aA (fun x=> ∀ p:Fin n×Fin n,
        cR row col x p.1=cR row col x p.2 → p.1=p.2) (n*n*(12*q+9)+3):=by
      simpa only [ZaL,Zan] using hall
    exact hp_predicate_congr (by intro x;simp only [Prod.forall,Zcd]) abN
  have aaN:aA (fun x=> ∀ i j,
      cR row col x i ≤ cR row col x j → i ≤ j) (n*n*(22*q+11)+3):=by
    have aak (p:Fin n×Fin n):aA
        (fun x=> cR row col x p.1 ≤ cR row col x p.2 → p.1 ≤ p.2) (22*q+10):=by
      by_cases he:p.1 ≤ p.2
      · apply hp_predicate_congr (P:=fun _:ι → Bool=> True) (by intro x;tauto)
        exact hp_mono (HY i₀ True) (by omega)
      · exact hp_predicate_congr (by intro x;tauto) (hp_predicate_not (Wf i₀ row col p.1 p.2))
    have hall:=xR i₀ aak
    have abN:aA (fun x=> ∀ p:Fin n×Fin n,
        cR row col x p.1 ≤ cR row col x p.2 → p.1 ≤ p.2) (n*n*(22*q+11)+3):=by
      simpa only [ZaL,Zan] using hall
    exact hp_predicate_congr (by intro x;simp only [Prod.forall]) abN
  have aco:aA (fun x=> ∀ c:HookGrid B,
      x (grid c)=true ↔ ∃ i,cR row col x i=(c.1.val,c.2.val))
      (B*B*(2*(n*(18*q+9)+4)+12)+3):=by
    have aaT (c:HookGrid B) (i:Fin n):aA
        (fun x=> cR row col x i=(c.1.val,c.2.val)) (18*q+7):=by
      have h:=hp_predicate_and (DK i₀ hq (row i) c.1.val (c.1.isLt.trans hB))
        (DK i₀ hq (col i) c.2.val (c.2.isLt.trans hB))
      have h':aA (fun x=>
          af (fun j=> x (row i j))=c.1.val ∧ af (fun j=> x (col i j))=c.2.val) (18*q+7):=by
        convert h using 1 <;> omega
      exact hp_predicate_congr (by intro x;exact ⟨fun h=> ZaA h.1 h.2,fun h=> ⟨congrArg ZaU h,congrArg Zbb h⟩⟩) h'
    have hext (c:HookGrid B):aA
        (fun x=> ∃ i,cR row col x i=(c.1.val,c.2.val)) (n*(18*q+9)+4):=by
      simpa only [Zan] using XH i₀ (aaT c)
    have adg (c:HookGrid B):aA
        (fun x=> x (grid c)=true ↔ ∃ i,cR row col x i=(c.1.val,c.2.val))
        (2*(n*(18*q+9)+4)+11):=by
      have hw:=yW (grid c)
      have he:=hext c
      have hh:=hp_predicate_and (MA hw he) (MA he hw)
      have hh':aA (fun x=>
          (x (grid c)=true → ∃ i,cR row col x i=(c.1.val,c.2.val)) ∧
          ((∃ i,cR row col x i=(c.1.val,c.2.val)) → x (grid c)=true))
          (2*(n*(18*q+9)+4)+11):=by
        convert hh using 1 <;> omega
      exact hp_predicate_congr (by intro x;tauto) hh'
    simpa only [ZaL,Zan] using xR i₀ adg
  have hh:=hp_predicate_and hbound (hp_predicate_and hinj (hp_predicate_and aaN aco))
  convert hh using 1 <;> first | rfl | unfold mC;omega
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
lemma Wu (B:ℕ) (lam:YoungDiagram):s0 B (diagramHookGrid B lam):=by
  intro a b hab hcd hb
  apply decide_eq_true
  have hle:(a.1.val,a.2.val) ≤ (b.1.val,b.2.val):=⟨hab,hcd⟩
  exact lam.isLowerSet hle (of_decide_eq_true hb)
lemma X8 {n B:ℕ} (f:Fin n → ℕ×ℕ) (grid:HookGrid B → Bool)
    (hl:s0 B grid) (hv:r3 n B f grid):IsLowerSet (Finset.univ.image f:Set (ℕ×ℕ)):=by
  intro b a hab hb
  obtain ⟨j,hj,hjb⟩:=Finset.mem_image.mp hb
  let cb:HookGrid B:=(⟨b.1,by rw [← hjb];exact (hv.1 j).1⟩,⟨b.2,by rw [← hjb];exact (hv.1 j).2⟩)
  let ca:HookGrid B:=(⟨a.1,hab.1.trans_lt cb.1.isLt⟩,⟨a.2,hab.2.trans_lt cb.2.isLt⟩)
  have hb':grid cb=true:=(hv.2.2.2 cb).mpr ⟨j,hjb⟩
  have ha':grid ca=true:=hl ca cb hab.1 hab.2 hb'
  obtain ⟨i,hi⟩:=(hv.2.2.2 ca).mp ha'
  exact Finset.mem_image.mpr ⟨i,Zat _,hi⟩
lemma Sq {n B:ℕ} (hB:n ≤ B) (f:Fin n → ℕ×ℕ) (grid:HookGrid B → Bool):
    s0 B grid ∧ r3 n B f grid ↔
      ∃ lam:Shape n,grid=diagramHookGrid B lam.val ∧
        ∃ T:SYT lam.val,(dc lam.property.1 T.val).val=f:=by
  constructor
  · rintro ⟨hl,hv⟩
    let D:YoungDiagram:=⟨Finset.univ.image f,X8 f grid hl hv⟩
    have Tm:D.cells.card=n:=by
      dsimp only [D]
      rw [Finset.card_image_of_injective _ hv.2.1,Zdq]
    let lam:Shape n:=⟨D,Tm,(oK D 0).trans_eq Tm⟩
    have hg:grid=diagramHookGrid B D:=by
      funext c
      apply Bool.eq_iff_iff.mpr
      rw [hv.2.2.2 c]
      change (∃ i,f i=(c.1.val,c.2.val)) ↔ decide ((c.1.val,c.2.val)∈Finset.univ.image f)=true
      rw [decide_eq_true_eq]
      simp only [Finset.mem_image,Zat,true_and]
    refine ⟨lam,hg,?_⟩
    apply (JA lam hB f).mp
    rw [← hg]
    exact hv
  · rintro ⟨lam,rfl,T,hT⟩
    exact ⟨Wu B lam.val,(JA lam hB f).mpr ⟨T,hT⟩⟩
lemma Z_ {ι:Type} {B:ℕ} (i₀:ι) (grid:HookGrid B → ι):
    aA (fun x=> s0 B (fun c=> x (grid c))) ((B*B)*(B*B)*6+3):=by
  have aak (p:HookGrid B×HookGrid B):aA
      (fun x=> p.1.1 ≤ p.2.1 → p.1.2 ≤ p.2.2 → x (grid p.2)=true → x (grid p.1)=true) 5:=by
    by_cases hle:p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2
    · have hh:=MA (yW (grid p.2)) (yW (grid p.1))
      exact hp_predicate_congr (by intro x;tauto) hh
    · apply hp_predicate_congr (P:=fun _:ι → Bool=> True) (by intro x;tauto)
      exact hp_mono (HY i₀ True) (by decide)
  have hh:=xR i₀ aak
  have hh':aA (fun x=> ∀ p:HookGrid B×HookGrid B,
      p.1.1 ≤ p.2.1 → p.1.2 ≤ p.2.2 → x (grid p.2)=true → x (grid p.1)=true) ((B*B)*(B*B)*6+3):=by
    simpa only [ZaL,Zan] using hh
  exact hp_predicate_congr (by intro x;simp only [Prod.forall,s0]) hh'
lemma XF {ι:Type} {n B q:ℕ} (i₀:ι) (hq:0 < q) (hB:B < 2^q)
    (grid:HookGrid B → ι) (row col:Fin n → Fin q → ι):
    aA (fun x=> s0 B (fun c=> x (grid c)) ∧
      r3 n B (cR row col x) (fun c=> x (grid c)))
      ((B*B)*(B*B)*6+3+mC n B q+1):=
  hp_predicate_and (Z_ i₀ grid) (Z9 i₀ hq hB grid row col)
end
section
set_option maxHeartbeats 600000
open BooleanPrograms
lemma WZ (n m:ℕ) (hq:0 < qubits m) (hB:n+1 < 2^qubits m):
    aA (iQ n m) (qF n m):=by
  let i₀:Fin (aq n m):=⟨0,by change 0 < 1+cw n (qubits m);omega⟩
  have hshape:=XF i₀ hq hB (inductionGridWire n m) (inductionRowWire n m) (inductionColWire n m)
  have Ph:aA (fun x=> ∀ j,x (m9 n m j)=x (l0 n m j)) (6*nA n+3):=
    hp_predicate_congr (by intro x;exact funext_iff) (Ee i₀ (m9 n m) (l0 n m))
  have hlast:aA (fun x=> ∀ j,x (kN n m j)=false) ((qubits m+qubits m)*2+3):=by
    have hb (j:Fin (qubits m+qubits m)):aA (fun x=> x (kN n m j)=false) 1:=by
      apply hp_predicate_congr (P:=fun x=> ¬x (kN n m j)=true)
        (by intro x;cases x (kN n m j) <;> decide)
      exact hp_predicate_not (yW _)
    simpa only [Zan] using xR i₀ hb
  exact hp_predicate_and hshape (hp_predicate_and Ph hlast)
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma Th (n m:ℕ) (hq:0 < qubits m) (hB:n+1 < 2^qubits m) (i:Fin (n+1)):
    aj (iG n m i) (lN n m):=
  hp_conditionalInvolution _ _ (WZ n m hq hB)
    (Zo (gQ n m) (by dsimp only [pz];omega) _ _)
lemma QO (n m:ℕ) (hq:0 < qubits m) (hB:n+1 < 2^qubits m) (i:Fin (n+1)):
    ∃ C:Circuit (aq n m) (aq n m),
      circuitSize C ≤ 27*aq n m+62*lN n m ∧
      (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (qE n m i):Op (Bits (aq n m))):=
  clean_booleanInvolutionCircuit _ (ru n m i) (Th n m hq hB i)
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma RY {B:ℕ} (x:Bits (B*B)):al (jJ x)=x:=by
  funext j
  simp only [al,jJ,Zbu]
lemma NX (n m:ℕ) (x:Bits (aq n m)):
    iQ n m x ↔
      (s0 (n+1) (jJ (fo n m x)) ∧
        r3 n (n+1) (jf n (qubits m) (ju n m x))
          (jJ (fo n m x))) ∧
      jc n m x=fo n m x ∧ jL n m x=(fun _=> false):=by
  constructor
  · rintro ⟨hshape,Ph,hlast⟩
    exact ⟨hshape,funext Ph,funext hlast⟩
  · rintro ⟨hshape,Ph,hlast⟩
    exact ⟨hshape,congrFun Ph,congrFun hlast⟩
lemma yE (n m:ℕ) (hq:n ≤ 2^qubits m) (x:Bits (aq n m)):
    iQ n m x ↔
      ∃ (lam:Shape n) (T:SYT lam.val),
        fo n m x=al (diagramHookGrid (n+1) lam.val) ∧
        ju n m x=vC (qubits m) hq lam T ∧
        jc n m x=fo n m x ∧
        jL n m x=(fun _=> false):=by
  rw [NX]
  constructor
  · rintro ⟨hshape,Ph,hlast⟩
    obtain ⟨lam,hgrid,T,hT⟩:=(Sq (by omega:n ≤ n+1)
      (jf n (qubits m) (ju n m x))
      (jJ (fo n m x))).mp hshape
    have hctrl:=congrArg al hgrid
    rw [RY] at hctrl
    refine ⟨lam,T,hctrl,?_,Ph,hlast⟩
    exact (QH hq (dc lam.property.1 T.val) _).mp hT.symm
  · rintro ⟨lam,T,hctrl,hold,Ph,hlast⟩
    refine ⟨?_,Ph,hlast⟩
    apply (Sq (by omega:n ≤ n+1) _ _).mpr
    refine ⟨lam,?_,T,?_⟩
    · rw [hctrl,p_]
    · rw [hold]
      exact (B5 hq (dc lam.property.1 T.val)).symm
end
section
lemma M8 (n m:ℕ) (a b:Bits (pz n)) (x:Bits (aq n m)):
    eL n m (oq n m a b x)=Zbv a b (eL n m x):=by
  funext j
  exact mI (gQ n m) (Zbv a b) x j
lemma Uf (n m:ℕ) (o t o' t':Bool)
    (old:Bits (kK n (qubits m))) (ctrl label:Bits (nA n))
    (cand cand':Bits (ay (n+1))) (last:Bits (qubits m+qubits m)):
    oq n m (kp n o t cand) (kp n o' t' cand')
      (ft n m o t old ctrl label cand last)=
      ft n m o' t' old ctrl label cand' last:=by
  apply Kh
  · change eL n m (oq n m (kp n o t cand) (kp n o' t' cand')
      (ft n m o t old ctrl label cand last))=
      eL n m (ft n m o' t' old ctrl label cand' last)
    have aav:eL n m (ft n m o t old ctrl label cand last)=kp n o t cand:=
      packInductionBits_tag n m o t old ctrl label cand last
    have ads:eL n m (ft n m o' t' old ctrl label cand' last)=kp n o' t' cand':=
      packInductionBits_tag n m o' t' old ctrl label cand' last
    rw [M8,aav,ads,ZdG]
  · intro j
    rw [u1]
    exact (congrFun (zu n m o t old ctrl label cand last) j).trans
      (congrFun (zu n m o' t' old ctrl label cand' last) j).symm
  · intro j
    rw [tN]
    exact (congrFun (k9 n m o t old ctrl label cand last) j).trans
      (congrFun (k9 n m o' t' old ctrl label cand' last) j).symm
  · intro j
    rw [uo]
    exact (congrFun (yO n m o t old ctrl label cand last) j).trans
      (congrFun (yO n m o' t' old ctrl label cand' last) j).symm
  · intro j
    rw [uH]
    exact (congrFun (packInductionBits_last n m o t old ctrl label cand last) j).trans
      (congrFun (packInductionBits_last n m o' t' old ctrl label cand' last) j).symm
lemma WT (n m:ℕ) (a b:Bits (pz n))
    (x:Bits (aq n m))
    (ha:eL n m x≠a) (hb:eL n m x≠b):oq n m a b x=x:=by
  apply Kh
  · change eL n m (oq n m a b x)=eL n m x
    rw [M8,ZcY ha hb]
  · exact u1 n m a b x
  · exact tN n m a b x
  · exact uo n m a b x
  · exact uH n m a b x
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma HP {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (lam:Shape n) (T:SYT lam.val)
    (o t:Bool) (cand:Bits (ay (n+1))):
    iQ n m (ft n m o t (vC (qubits m) hq lam T)
      (al (diagramHookGrid (n+1) lam.val)) (al (diagramHookGrid (n+1) lam.val)) cand (fun _=> false)):=by
  apply (yE n m hq _).mpr
  refine ⟨lam,T,k9 _ _ _ _ _ _ _ _ _,zu _ _ _ _ _ _ _ _ _,?_,
    packInductionBits_last _ _ _ _ _ _ _ _ _⟩
  exact (yO n m o t _ _ _ cand _).trans (k9 n m o t _ _ _ cand _).symm
lemma BV {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (lam:Shape n)
    (i:Fin (n+1)) (P:Fin (spechtDim lam)):iQ n m (fM m hq lam (i,P)):=by
  rw [kE]
  exact HP m hq lam _ false false _
lemma Pb {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (lam:Shape n)
    (P:Fin (spechtDim lam)):iQ n m (il m hq lam P):=by
  rw [m8]
  exact HP m hq lam _ true true _
lemma Ui {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (lam:Shape n)
    (i:Fin (n+1)) (P:Fin (spechtDim lam)):eL n m (fM m hq lam (i,P))=rv n i:=by
  rw [kE]
  exact packInductionBits_tag _ _ _ _ _ _ _ _ _
lemma U3 {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (lam:Shape n)
    (P:Fin (spechtDim lam)):eL n m (il m hq lam P)=rV n:=by
  rw [m8]
  exact packInductionBits_tag _ _ _ _ _ _ _ _ _
lemma S_ {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1))
    (x:Bits (aq n m)):
    iQ n m x ∧ eL n m x=rv n i ↔
      ∃ s:cz n,x=b9 m hq i s:=by
  constructor
  · rintro ⟨abC,aaZ⟩
    obtain ⟨lam,T,hctrl,hold,Ph,hlast⟩:=(yE n m hq x).mp abC
    let cand:=vt (n+1) (ay (n+1))
      (ZaJ (lT (n+1) (by omega))) i
    have hpack:=HO n m x false false cand aaZ
    rw [Ph,hlast,hold,hctrl] at hpack
    refine ⟨⟨lam,aK lam T⟩,?_⟩
    change x=fM m hq lam (i,aK lam T)
    rw [kE,Zah]
    exact hpack
  · rintro ⟨⟨lam,P⟩,rfl⟩
    exact ⟨BV m hq lam i P,Ui m hq lam i P⟩
lemma Uh {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m)
    (x:Bits (aq n m)):
    iQ n m x ∧ eL n m x=rV n ↔
      ∃ s:cz n,x=fU m hq s:=by
  constructor
  · rintro ⟨abC,aaZ⟩
    obtain ⟨lam,T,hctrl,hold,Ph,hlast⟩:=(yE n m hq x).mp abC
    have hpack:=HO n m x true true (fun _=> false) aaZ
    rw [Ph,hlast,hold,hctrl] at hpack
    refine ⟨⟨lam,aK lam T⟩,?_⟩
    change x=il m hq lam (aK lam T)
    rw [m8,Zah]
    exact hpack
  · rintro ⟨⟨lam,P⟩,rfl⟩
    exact ⟨Pb m hq lam P,U3 m hq lam P⟩
lemma Pa {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1)) (s:cz n):
    iG n m i (b9 m hq i s)=fU m hq s:=by
  rcases s with ⟨lam,P⟩
  change lq (oq n m (rv n i) (rV n))
    (iQ n m) (fM m hq lam (i,P))=il m hq lam P
  rw [lq,if_pos (BV m hq lam i P),
    kE,m8]
  exact Uf n m false false true true _ _ _ _ _ _
lemma X_ {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1)) (s:cz n):
    iG n m i (fU m hq s)=b9 m hq i s:=by
  have h:=congrArg (iG n m i) (Pa m hq i s)
  exact h.symm.trans ((ru n m i) _)
lemma Wd {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1))
    (x:Bits (aq n m))
    (hin:¬∃ s:cz n,x=b9 m hq i s)
    (hseed:¬∃ s:cz n,x=fU m hq s):iG n m i x=x:=by
  by_cases hg:iQ n m x
  · have ha:eL n m x≠rv n i:=fun ht=> hin ((S_ m hq i x).mp ⟨hg,ht⟩)
    have hb:eL n m x≠rV n:=fun ht=> hseed ((Uh m hq x).mp ⟨hg,ht⟩)
    rw [iG,lq,if_pos hg]
    exact WT n m _ _ x ha hb
  · rw [iG,lq,if_neg hg]
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
lemma Hg {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e:a ↪ b) (p:Zae a):
    (ke (aa e) (a6 e) (ah p):Op b)=
      (ah (p.viaEmbedding e):Op b):=by
  let E:=aa e
  let U:=ke E (a6 e) (ah p)
  have hcol (y:b):(U:Op b)*ᵥbasisColumn y=ak ((p.viaEmbedding e) y):=by
    by_cases hy:y∈Set.range e
    · obtain ⟨x,rfl⟩:=hy
      have hU:(U:Op b)*E=E*(ah p:Op a):=
        unitaryExtension_intertwines E (a6 e) (ah p)
      rw [← inclusionMatrix_mulVec_basisColumn e x,Zap]
      calc
        _=(E*(ah p:Op a))*ᵥbasisColumn x:=
          congrArg (fun M:Matrix b a ℂ=> M*ᵥbasisColumn x) hU
        _=ak (e (p x)):=by
          rw [← Zap,de,inclusionMatrix_mulVec_basisColumn]
        _=_:=by rw [Zgf]
    · have hz:Eᴴ*ᵥbasisColumn y=0:=by
        funext x
        rw [yU]
        have hne:e x ≠ y:=fun he=> hy ⟨x,he⟩
        simp only [ak,if_neg hne,Pi.zero_apply]
      rw [Zgo _ _ y hy]
      change bh E (ah p:Op a)*ᵥbasisColumn y=ak y
      unfold bh
      simp only [Matrix.add_mulVec,Matrix.sub_mulVec,ZbW,← Zap,
        hz,Matrix.mulVec_zero,zero_add,sub_zero]
  ext x y
  have he:=hcol y
  rw [← de (p.viaEmbedding e) y,matrix_mulVec_basisColumn,matrix_mulVec_basisColumn] at he
  exact congrFun he x
lemma NV {a b:Type} [DecidableEq a] [DecidableEq b]
    (e f:a ↪ b) (hef:∀ x y,e x≠f y):
    eE (aa e) (aa f)=aa (rP e f hef):=by
  ext x ⟨i,s⟩
  cases s <;> rfl
lemma CK {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e f:a ↪ b) (hef:∀ x y,e x≠f y)
    (hEF:(aa e)ᴴ*aa f=0):
    (fe (aa e) (aa f)
      (a6 e) (a6 f) hEF:Op b)=
      (ah (Equiv.Perm.viaEmbedding (pG a) (rP e f hef)):Op b):=by
  change bh (eE (aa e) (aa f)) (ah (pG a):Op (a×Bool))=_
  rw [NV e f hef]
  exact Hg (rP e f hef) (pG a)
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
lemma D_ {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1)):
    qE n m i=
      Equiv.Perm.viaEmbedding (pG (cz n)) (sJ m hq i):=by
  let E:=b9 m hq i
  let B:=fU m hq
  let J:=sJ m hq i
  let p:Zae (cz n×Bool):=pG (cz n)
  apply ZcU
  intro x
  change iG n m i x=(p.viaEmbedding J) x
  by_cases hin:∃ s:cz n,x=E s
  · obtain ⟨s,rfl⟩:=hin
    have hv:(p.viaEmbedding J) (E s)=B s:=by
      change (p.viaEmbedding J) (J (s,false))=J (s,true)
      rw [Zgf]
      rfl
    exact (Pa m hq i s).trans hv.symm
  · by_cases hseed:∃ s:cz n,x=B s
    · obtain ⟨s,rfl⟩:=hseed
      have hv:(p.viaEmbedding J) (B s)=E s:=by
        change (p.viaEmbedding J) (J (s,true))=J (s,false)
        rw [Zgf]
        rfl
      exact (X_ m hq i s).trans hv.symm
    · have hnot:x∉Set.range J:=by
        rintro ⟨⟨s,b⟩,he⟩
        cases b
        · exact hin ⟨s,he.symm⟩
        · exact hseed ⟨s,he.symm⟩
      rw [Zgo _ _ x hnot]
      exact Wd m hq i x hin hseed
lemma Ug {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1)):
    (ah (qE n m i):Op (Bits (aq n m)))=
      (kO m hq i:Op (Bits (aq n m))):=by
  have h:=CK (b9 m hq i) (fU m hq)
    (inductionGlobalInput_seed_disjoint m hq i) (qi m hq i)
  rw [D_ m hq i]
  exact h.symm
lemma Jo (n m:ℕ) (hq:0 < qubits m) (hB:n+1 < 2^qubits m) (i:Fin (n+1)):
    ∃ C:Circuit (aq n m) (aq n m),
      circuitSize C ≤ 27*aq n m+62*lN n m ∧
      (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (kO m (by omega) i:Op (Bits (aq n m))):=by
  obtain ⟨C,hs,ho,hc⟩:=QO n m hq hB i
  refine ⟨C,hs,ho,?_⟩
  rw [Ug m (by omega) i] at hc
  exact hc
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {a b t:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq t]
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Kf (n:ℕ) (i:Fin (n+1)):
    (lM n i).length ≤ 2*n:=(vf n i).choose_spec.1
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Gl (w r:ℕ):
    (2:ℝ)^w*((2:ℝ)^(r+w))⁻¹=((2:ℝ)^r)⁻¹:=by
  rw [pow_add]
  field_simp
lemma Jp (n m r:ℕ) (hm:n+1 ≤ m) (hq:0 < qubits m)
    (ws:List (Adjacent (n+1))):
    ∃ (V:Zab (Bits (aq n m)) ℂ)
      (C:Circuit (aq n m) (aq n m)),
      circuitSize C ≤ gA n m ws.length r ∧
      (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aq n m))) ∧
      ∀ x y,‖(V:Op (Bits (aq n m))) x y-
        (oa n m ws:Op (Bits (aq n m))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  let w:=aq n m
  obtain ⟨Vup,Cup,adQ,aeq,aec,ad8⟩:=TD n (qubits m) (r+w) hq
  obtain ⟨Cy,hsy,hoy,hcy⟩:=TC n m hm ws
  obtain ⟨Dy,hsdy,adZ,aee⟩:=TF Cy (i1 n m ws) hcy
  let e:=ig 1 (cw n (qubits m))
  let D0:=cS Cup e
  let U0:=c6 e (i2 n (qubits m))
  let V0:=c6 e Vup
  let Y:=aO (i1 n m ws)
  have hc0:circuitUnitary D0*inputEmbedding D0=inputEmbedding D0*(V0:Op (Bits w)):=
    selectedCircuit_clean Cup e Vup aec
  refine ⟨Y*V0,b8 D0 Dy,?_,wE D0 Dy (fun _=> rfl) adZ,?_,?_⟩
  · rw [wN,wQ]
    have acI:circuitSize Dy ≤ (gl n m ws.length+1)*(gl n m ws.length+80002):=
      hsdy.trans (Zdf (by unfold gl;omega) (by unfold gl;omega))
    unfold gA pl
    dsimp only [w] at adQ
    omega
  · exact composeCircuit_clean_intertwines D0 Dy (fun _=> rfl) _ _ hc0 aee
  · intro x y
    have h0:∀ a b,‖(V0:Op (Bits w)) a b-(U0:Op (Bits w)) a b‖ ≤ ((2:ℝ)^(r+w))⁻¹:=
      liftWireUnitary_entry_error e _ _ _ (by positivity) ad8
    have hY:∀ a b,‖(Y:Op (Bits w)) a b-(Y:Op (Bits w)) a b‖ ≤ (0:ℝ):=by intro a b;simp
    have he:=Hf Y V0 Y U0 0 (((2:ℝ)^(r+w))⁻¹) (by norm_num) (by positivity) hY h0 x y
    have abp:(Zaa (Bits w):ℝ)*(0+((2:ℝ)^(r+w))⁻¹)=((2:ℝ)^r)⁻¹:=by
      simp only [zero_add,Zdp,Zan,ZeH,ZdH,Zed]
      exact Gl w r
    rw [abp] at he
    change ‖(Y*V0:Zab (Bits w) ℂ) x y-
      (Y*U0:Zab (Bits w) ℂ) x y‖ ≤ ((2:ℝ)^r)⁻¹
    exact he
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {F n m q L r:ι → ℕ}
end
section
variable {ι:Type} {F n B q m:ι → ℕ}
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
lemma Pc (n m:ℕ) (hq:n ≤ 2^qubits m):
    (mK n m hq).prod=dF n m hq:=by
  have h (ks:List (Fin (n+1))):
      (ks.flatMap (fun i=> [ek n m i,kO m hq i,star (ek n m i)])).prod=
      (ks.map (tO n m hq)).prod:=by
    induction ks with
    | nil=> rfl
    | cons i ks ih=> simp only [List.flatMap_cons,Zdm,Zcc,ZbN,mul_one,
        ZcE,ih,tO,mul_assoc]
  exact h _
lemma Mv (n m:ℕ) (hq:n ≤ 2^qubits m):
    (mK n m hq).length=3*(n+1):=by
  have h (ks:List (Fin (n+1))):
      (ks.flatMap (fun i=> [ek n m i,kO m hq i,star (ek n m i)])).length=3*ks.length:=by
    induction ks with
    | nil=> rfl
    | cons i ks ih=> simp only [List.flatMap_cons,ZbP,ZaD,Zbp,ih];omega
  dsimp only [mK]
  simpa only [Zgd] using h (ZeA (n+1))
lemma Ch (n m r:ℕ) {L T:ℕ} (h:L ≤ T):
    gA n m L r ≤ gA n m T r:=by
  have hy:gl n m L ≤ gl n m T:=by
    unfold gl
    exact Zcu (ZcB _ h) _
  unfold gA
  exact Zcu (Zdf (Zek hy _) (Zek hy _)) _
lemma PC (n m r:ℕ) (hm:n+1 ≤ m) (hq:0 < qubits m) (hB:n+1 < 2^qubits m)
    (U:Zab (Bits (aq n m)) ℂ) (hU:U∈mK n m (by omega)):
    ∃ (V:Zab (Bits (aq n m)) ℂ)
      (C:Circuit (aq n m) (aq n m)),
      circuitSize C ≤ iz n m r ∧ (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aq n m))) ∧
      ∀ x y,‖(V:Op (Bits (aq n m))) x y-(U:Op (Bits (aq n m))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  obtain ⟨i,hi,hUi⟩:=List.mem_flatMap.mp hU
  have hp:∃ (V:Zab (Bits (aq n m)) ℂ)
      (C:Circuit (aq n m) (aq n m)),
      circuitSize C ≤ iz n m r ∧ (∀ j,(C.output j).val=j.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aq n m))) ∧
      ∀ x y,‖(V:Op (Bits (aq n m))) x y-
        (ek n m i:Op (Bits (aq n m))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
    obtain ⟨V,C,hs,ho,hc,he⟩:=Jp n m r hm hq (lM n i)
    refine ⟨V,C,hs.trans ?_,ho,hc,he⟩
    have hb:=Ch n m r (Kf n i)
    unfold iz
    omega
  simp only [Zca,Zcj,or_false] at hUi
  rcases hUi with h|h|h
  · subst U
    exact hp
  · subst U
    obtain ⟨C,hs,ho,hc⟩:=Jo n m hq hB i
    refine ⟨kO m (by omega) i,C,hs.trans ?_,ho,hc,?_⟩
    · unfold iz
      omega
    · intro x y
      simp only [sub_self,norm_zero]
      positivity
  · subst U
    exact exists_cleanAdjointApproximation (ek n m i) (((2:ℝ)^r)⁻¹) hp
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Ty {N r:ℕ} (j:Fin N) (S:Finset (Fin N)) (x:Bits (N*r)):
    g8 (h_ j S x)=∑ i∈S,e5 j x i:=by
  unfold g8
  have hsub:(∑ i∈S,(h_ j S x i).toNat)=∑ i:Fin N,(h_ j S x i).toNat:=by
    apply Zfp (Zfi S)
    intro i hi hnot
    unfold h_
    rw [if_neg (fun hh=> hnot hh.1)]
    rfl
  rw [← hsub]
  apply Zaj rfl
  intro i hS
  unfold h_ e5
  by_cases hij:i.val ≤ j.val
  · rw [if_pos ⟨hS,hij⟩]
    by_cases he:cu x i=cu x j
    · rw [if_pos ⟨hij,he⟩,(kR _ _).mpr he]
      rfl
    · rw [if_neg (by tauto)]
      have hb:mZ (cu x i) (cu x j)=false:=Bool.eq_false_iff.mpr (fun h=> he ((kR _ _).mp h))
      rw [hb]
      rfl
  · rw [if_neg (by tauto),if_neg (by tauto)]
    rfl
lemma Oi {N r:ℕ} (j:Fin N) (S:Finset (Fin N)) (x:Bits (N*r)):
    af (oP j S x)=∑ i∈S,e5 j x i:=by
  unfold oP
  rw [bL ((A1 _).trans_lt (Ak N)),Ty]
lemma RS {N r:ℕ} (hN:0 < N) (hr:0 < r) (j:Fin N) (S:Finset (Fin N)):
    aj (oP (r:=r) j S) (oQ N r):=by
  let i₀:Fin (N*r):=⟨0,by positivity⟩
  have Hi (i:Fin N):aj (fun (x:Bits (N*r)) (_:Unit)=> h_ j S x i) (6*r+3):=by
    by_cases h:i∈S ∧ i.val ≤ j.val
    · simp only [h_,if_pos h]
      exact Lq i₀ (fun k=> finProdFinEquiv (i,k)) (fun k=> finProdFinEquiv (j,k))
    · simp only [h_,if_neg h]
      exact hp_mono (hp_const i₀ false) (by omega)
  have H:=wF (fun (x:Bits (N*r)) (i:Fin N)=> h_ j S x i) Hi
  have HC:=hp_comp H (E3 (⟨0,hN⟩:Fin N) (r:=ch N) id)
  convert HC using 1
  · rfl
  · simp only [oQ,Zan]
    ring
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma Oq (N r:ℕ) (hN:0 < N) (hr:0 < r) (j:Fin N) (accuracy:ℕ):
    ∃ (V:Zab (Bits (dX N r)) ℂ)
      (C:Circuit (dX N r) (dX N r)),
      circuitSize C ≤ p0 N r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (dX N r))) ∧
      ∀ x y,‖(V:Op (Bits (dX N r))) x y-
        (nr N r hN j:Op (Bits (dX N r))) x y‖ ≤
          ((2:ℝ)^accuracy)⁻¹:=by
  exact xG (a:=N*r) (by positivity)
    (aM N) (⟨0,hN⟩:Fin N) (e5 j) (oP j)
    (qU hN) (RS hN hr j) (Oi j) accuracy
end
section
end
section
end
section
open Matrix
end
section
end
section
open Matrix
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
open Matrix
end
section
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma G6 (n m r:ℕ) (hm:n+1 ≤ m) (hB:n+1 < 2^qubits m):
    ∃ (V:Zab (Bits (aq n m)) ℂ)
      (C:Circuit (aq n m) (aq n m)),
      circuitSize C ≤ jM n m r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aq n m))) ∧
      ∀ x y,‖(V:Op (Bits (aq n m))) x y-
        (dF n m (by omega):Op (Bits (aq n m))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  have hq:0 < qubits m:=by
    by_contra hh
    have hz:qubits m=0:=by omega
    rw [hz,pow_zero] at hB
    omega
  let hn:n ≤ 2^qubits m:=by omega
  let factors:=mK n m hn
  let precision:=r+(aq n m+2)*factors.length
  obtain ⟨V,C,hs,ho,hc,he⟩:=an factors
    (iz n m precision) (((2:ℝ)^precision)⁻¹) (by positivity) (by
      intro U hU
      exact PC n m precision hm hq hB U hU)
  have hp:factors.prod=dF n m hn:=Pc n m hn
  refine ⟨V,C,?_,ho,hc,?_⟩
  · dsimp only [precision,factors] at hs
    rw [Mv] at hs
    exact hs
  · intro x y
    have h:=(he x y).trans (unitaryProduct_precision_factor (aq n m) factors.length r)
    simpa only [hp] using h
end
section
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma PF {N m:ℕ} (t:Fin N) (r:ℕ)
    (hm:N ≤ m) (hq:N < 2^qubits m):
    ∃ (V:Zab (Bits (ao N (qubits m))) ℂ)
      (C:Circuit (ao N (qubits m)) (ao N (qubits m))),
      circuitSize C ≤ tl N m r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ao N (qubits m)))) ∧
      ∀ x y,‖(V:Op (Bits (ao N (qubits m)))) x y-
        (iv t hq:Op (Bits (ao N (qubits m)))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  have h:=exists_cleanLiftApproximation (aV (m:=m) t)
    (dF t.val m (by omega)) (((2:ℝ)^r)⁻¹) (by positivity)
    (G6 t.val m r (by omega) (by omega))
  obtain ⟨V,C,hs,ho,hc,he⟩:=h
  refine ⟨V,C,hs.trans ?_,ho,hc,he⟩
  apply Zcu
  exact Finset.le_sup (s:=ZbI) (f:=fun t:Fin N=> jM t.val m r) (Zat t)
lemma Im {N:ℕ} (q:ℕ) (t:Fin N) (hq:0 < q):
    ∃ C:Circuit (ao N q) (ao N q),
      circuitSize C ≤ np N q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(fX q t:Op (Bits (ao N q))):=by
  obtain ⟨C,hs,ho,hc⟩:=Vv t.val q hq
  refine ⟨cS C (fD q t),?_,fun _=> rfl,
    selectedCircuit_clean_permutation _ _ C hc⟩
  rw [wQ]
  have ht:t.val*q+q ≤ N*q:=by
    calc
      _=(t.val+1)*q:=by ring
      _ ≤ N*q:=ZcB q (by omega)
  have hb:pY t.val q ≤ (N*q)*(3*q+q*(12*q+14)):=by
    exact ZcB _ ht
  unfold np
  omega
end
section
end
section
open Matrix
lemma AO (N r:ℕ) (hN:0 < N) (m:ℕ) (hm:m ≤ N):
    (gj N r hN m hm).length=2*m:=by
  simp only [gj,List.length_flatten,List.map_reverse,List.sum_reverse,Zet,List.sum_ofFn]
  simp
  omega
lemma J0 (N r:ℕ) (hN:0 < N) (m:ℕ) (hm:m ≤ N):
    (gj N r hN m hm).prod=fp N r hN m hm:=by
  induction m with
  | zero=> simp only [gj,Zfz,List.reverse_nil,List.flatten_nil,ZbN,fp]
  | succ m ih=>
    simp only [gj,ZfA,ZfB,List.reverse_append,
      List.reverse_singleton,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,Zdm,
      Zcc,ZbN,mul_one]
    change kY r (qubits N+1) (⟨m,by omega⟩:Fin N)*
      lj N r hN (⟨m,by omega⟩:Fin N)*
        (gj N r hN m (by omega)).prod=fp N r hN (m+1) hm
    rw [ih]
    rfl
end
section
open Matrix
end
section
end
section
open BooleanPrograms
end
section
end
section
open BooleanPrograms
end
section
set_option maxHeartbeats 600000
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma QB (q:ℕ):
    ∃ C:Circuit q q,circuitSize C≤5*(q+1)^2 ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(gp q:Op (Bits q)):=by
  induction q with
  | zero=>
    refine ⟨gX [],by simp [circuitSize,gX],fun _=>rfl,?_⟩
    rw [nn]
    simp only [circuitUnitary,gX,Zez,gp,Zdl,
      ZaO,ZaF]
  | succ q ih=>
    obtain ⟨C,hs,ho,hc⟩:=ih
    let D:=cS C (lz q)
    let G:Circuit (q+1) (q+1):=gX [.one (Zal q) nM]
    have hD:circuitUnitary D*inputEmbedding D=inputEmbedding D*
        aP (lz q) (gp q:Op (Bits q)):=selectedCircuit_clean C _ _ hc
    have hG:circuitUnitary G*inputEmbedding G=inputEmbedding G*gateMatrix (.one (Zal q) nM):=by
      rw [nn]
      simp only [circuitUnitary,G,gX,ZcL,Zez,ZaO,ZaF]
    refine ⟨b8 D G,?_,wE D G (fun _=>rfl) (fun _=>rfl),?_⟩
    · rw [wN,wQ]
      have hGs:circuitSize G=q+2:=by
        simp only [G,circuitSize,gX,ZfJ]
      rw [hGs]
      nlinarith
    · have hh:=composeCircuit_clean_intertwines D G (fun _=>rfl) _ _ hD hG
      simpa only [gp,ZbA,c6] using hh
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open BooleanPrograms
end
section
end
section
open Matrix
end
section
end
section
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Un {ι:Type} (i₀:ι) {N q L:ℕ} (a:Fin N×Fin L → ι) (i:Fin q → ι):
    aj (fun x=>qV (fun p=>x (a p)) (fun k=>x (i k)))
      (L*(N*(2*q+14)+3)):=by
  have H (t:Fin L) (j:Fin N):=wH
    (hp_bitsEqual_const i₀ i (fun k:Fin q=>Zay j.val k.val))
    (hp_wire (fun _:Unit=>a (j,t))) (hp_const i₀ false)
  have HH (t:Fin L):=aaM i₀
    (fun x j=>if mZ (fun k=>x (i k)) (fun k:Fin q=>Zay j.val k.val) then x (a (j,t)) else false)
    (H t)
  convert x8 (fun x t=>qV (fun p=>x (a p)) (fun k=>x (i k)) t) HH using 1 <;> ring
end BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma DM {n q:ℕ} (hn:0 < n) (hq:0 < q):
    aj (@iW n q) (mG n q):=by
  let i₀:Fin (n*q+n*q):=⟨0,by positivity⟩
  have H (p:Fin (n*q)):=hp_map
    (Un i₀ (fun a:Fin n×Fin q=> (finProdFinEquiv a).castAdd (n*q))
      (fun k:Fin q=> (finProdFinEquiv ((finProdFinEquiv.symm p).1,k)).natAdd (n*q)))
    (fun _:Unit=> (finProdFinEquiv.symm p).2)
  have HA:=wF (fun (z:Bits (n*q+n*q)) (p:Fin (n*q))=> iW z p) H
  convert HA using 1 <;> simp only [mG,Zan] <;> ring
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Wk {w:ℕ} (src:Fin w → Option (Fin w)):
    aj (ja src) (w*4):=by
  apply x8
  intro i
  cases hi:src i with
  | none=>
    have h:=hp_mono (hp_wire (fun _:Unit=> i)) (by omega:0 ≤ 4)
    simpa only [ja,hi,ZbR] using h
  | some j=>
    have h:=Q0 i j
    convert h using 1
    funext x u
    simp only [ja,hi]
    cases x i <;> cases x j <;> rfl
lemma clean_parallelXorWireCircuit {w:ℕ} (src:Fin w → Option (Fin w))
    (hs:∀ i j,src i=some j → src j=none):
    ∃ C:Circuit w w,circuitSize C ≤ 275*w ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (parallelXorWirePermutation src hs):Op (Bits w)):=by
  obtain ⟨C,hc,ho,xZ⟩:=clean_booleanInvolutionCircuit (ja src)
    (parallelXorWireMap_involutive src hs) (Wk src)
  refine ⟨C,?_,ho,xZ⟩
  omega
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma MX {N q:ℕ} (t:Fin N):
    ∃ C:Circuit (ao N q) (ao N q),
      circuitSize C ≤ 275*ao N q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (bK (q:=q) t):Op (Bits (ao N q))):=
  clean_parallelXorWireCircuit _ _
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma xq {N q:ℕ} (t:Fin N):
    ∃ C:Circuit (ao N q) (ao N q),
      circuitSize C ≤ ao N q+15*min q (ay (t.val+1)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (a7 (q:=q) t):Op (Bits (ao N q))) ∧
      (∀ x i,a7 (q:=q) t x (h9 t i)=x (ff t i)) ∧
      (∀ x i,a7 (q:=q) t x (ff t i)=x (h9 t i)) ∧
      (∀ x k,(∀ i,h9 t i≠k) → (∀ i,ff t i≠k) →
        a7 (q:=q) t x k=x k):=
  (exists_cleanDisjointSwapCircuit (h9 (q:=q) t) (ff t)
    (fourierMoveWire_disjoint t)).choose_spec
lemma MY {N q:ℕ} (t:Fin N):
    ∃ C:Circuit (ao N q) (ao N q),
      circuitSize C ≤ ao N q+15*q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (a7 (q:=q) t):Op (Bits (ao N q))):=by
  obtain ⟨C,hs,ho,hc,_⟩:=xq (q:=q) t
  exact ⟨C,hs.trans (by have h:=Zel q (ay (t.val+1));omega),ho,hc⟩
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma PE {N q:ℕ} (t:Fin N):
    ∃ C:Circuit (ao N q) (ao N q),
      circuitSize C ≤ 276*ao N q+15*q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (fI (q:=q) t):Op (Bits (ao N q))):=by
  obtain ⟨A,hsA,hoA,hcA⟩:=MX (q:=q) t
  obtain ⟨B,hsB,hoB,hcB⟩:=MY (q:=q) t
  refine ⟨b8 A B,?_,wE A B hoA hoB,?_⟩
  · rw [wN]
    omega
  · have h:=composeCircuit_clean_intertwines A B hoA _ _ hcA hcB
    rw [kT] at h
    exact h
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma KA {N m:ℕ} (t:Fin N) (r:ℕ) (hm:N ≤ m) (hq:N < 2^qubits m):
    ∃ (V:Zab (Bits (ao N (qubits m))) ℂ)
      (C:Circuit (ao N (qubits m)) (ao N (qubits m))),
      circuitSize C ≤ oI N m r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ao N (qubits m)))) ∧
      ∀ x y,‖(V:Op (Bits (ao N (qubits m)))) x y-
        (ic t hq:Op (Bits (ao N (qubits m)))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  obtain ⟨A,hAs,hAo,hAc⟩:=PE (q:=qubits m) t
  obtain ⟨V,B,hBs,hBo,hBc,hBe⟩:=PF t r hm hq
  let P:=ah (fI (q:=qubits m) t)
  refine ⟨V*P,b8 A B,?_,wE A B hAo hBo,
    composeCircuit_clean_intertwines A B hAo P V hAc hBc,?_⟩
  · rw [wN]
    unfold oI
    omega
  · intro x y
    change ‖((V:Op (Bits (ao N (qubits m))))*(P:Op (Bits (ao N (qubits m))))) x y-
      ((iv t hq:Op (Bits (ao N (qubits m))))*(P:Op (Bits (ao N (qubits m))))) x y‖ ≤ _
    rw [pQ,pQ]
    exact hBe _ _
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
lemma FQ (N m:ℕ) (hq:N < 2^qubits m):
    (mo N m hq).length=2*N:=by
  simp only [mo,ZbP,ZcQ,Zfh,Zgd]
  omega
lemma Io (N m r:ℕ) (hm:N ≤ m) (hq:N < 2^qubits m)
    (U:Zab (Bits (ao N (qubits m))) ℂ)
    (hU:U∈mo N m hq):
    ∃ (V:Zab (Bits (ao N (qubits m))) ℂ)
      (C:Circuit (ao N (qubits m)) (ao N (qubits m))),
      circuitSize C ≤ n3 N m r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ao N (qubits m)))) ∧
      ∀ x y,‖(V:Op (Bits (ao N (qubits m)))) x y-
        (U:Op (Bits (ao N (qubits m)))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  rcases List.mem_append.mp hU with hU|hU
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hU
    obtain ⟨V,C,hs,ho,hc,he⟩:=KA t r hm hq
    exact ⟨V,C,hs.trans (ZdM _ _),ho,hc,he⟩
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hU
    have hq':0 < qubits m:=by
      by_contra hh
      have hz:qubits m=0:=by omega
      rw [hz,pow_zero] at hq
      have htN:=t.isLt
      omega
    obtain ⟨C,hs,ho,hc⟩:=Im (qubits m) t hq'
    refine ⟨fX (qubits m) t,C,hs.trans ?_,ho,hc,?_⟩
    · exact Nat.le_add_left _ _
    · intro x y
      simp only [sub_self,norm_zero]
      positivity
end
section
end
section
open BooleanPrograms
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
end
section
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
set_option maxHeartbeats 800000
end
section
set_option maxHeartbeats 1600000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1200000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma In (N m r:ℕ) (hm:N ≤ m) (hq:N < 2^qubits m):
    ∃ (V:Zab (Bits (ao N (qubits m))) ℂ)
      (C:Circuit (ao N (qubits m)) (ao N (qubits m))),
      circuitSize C ≤ lk N m r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ao N (qubits m)))) ∧
      ∀ x y,‖(V:Op (Bits (ao N (qubits m)))) x y-
        (j5 N m hq:Op (Bits (ao N (qubits m)))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  let factors:=mo N m hq
  let precision:=r+(ao N (qubits m)+2)*factors.length
  obtain ⟨V,C,hs,ho,hc,he⟩:=an factors
    (n3 N m precision) (((2:ℝ)^precision)⁻¹) (by positivity) (by
      intro U hU
      exact Io N m precision hm hq U hU)
  refine ⟨V,C,?_,ho,hc,?_⟩
  · dsimp only [precision,factors] at hs
    rw [FQ] at hs
    exact hs
  · intro x y
    exact (he x y).trans (unitaryProduct_precision_factor (ao N (qubits m)) factors.length r)
end
section
open Matrix
open BooleanPrograms
lemma KB (N m q accuracy:ℕ) (h:qubits m=q) (hm:N ≤ m) (hq:N < 2^qubits m):
    ∃ (V:Zab (Bits (ao N q)) ℂ) (C:Circuit (ao N q) (ao N q)),
      circuitSize C ≤ lk N m accuracy ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ao N q))) ∧
      ∀ x y,‖(V:Op (Bits (ao N q))) x y-
        (qn N m q h hq:Op (Bits (ao N q))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  cases h
  exact In N m accuracy hm hq
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma hp_wordEarlier {n r:ℕ} (i₀:Fin (n*r)) (i j:Fin n):
    aA (fun x:Bits (n*r)=> uN x i j) (11*r+4):=by
  by_cases h:j.val < i.val
  · simp only [uN,if_pos h]
    have H:=hp_predicate_not (xF (q:=r) i₀
      (fun k=> finProdFinEquiv (i,k)) (fun k=> finProdFinEquiv (j,k)))
    exact hp_predicate_congr (by
      intro x
      change (¬af (cu x i) < af (cu x j)) ↔
        af (cu x j) ≤ af (cu x i)
      omega) H
  · simp only [uN,if_neg h]
    exact hp_mono (xF (q:=r) i₀ (fun k=> finProdFinEquiv (j,k)) (fun k=> finProdFinEquiv (i,k))) (by omega)
lemma HX {n r:ℕ} (hn:0 < n) (hr:0 < r) (i:Fin n):
    aj (fun x:Bits (n*r)=> r9 x i) (s3 n r):=by
  let i₀:Fin (n*r):=⟨0,by positivity⟩
  have H:=wF (fun (x:Bits (n*r)) (j:Fin n)=> fc (uN x i j))
    (fun j=> hp_wordEarlier i₀ i j)
  have HC:=hp_comp H (Ul (⟨0,hn⟩:Fin n) id)
  convert HC using 1
  · rfl
  · simp only [s3,Zan]
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma YF {n r:ℕ} (hn:0 < n) (hr:0 < r):
    aj (fun x:Bits (n*r)=> fun p:Fin n×Fin r=> we x p.1 p.2) (oB n r):=by
  let i₀:Fin (n*r):=⟨0,by positivity⟩
  have H (p:Fin n×Fin r) (i:Fin n):=hp_mul
    (hp_map (HX hn hr i) (fun _:Unit=> p.1.castSucc))
    (hp_wire (fun _:Unit=> finProdFinEquiv (i,p.2)))
  have HS (p:Fin n×Fin r):=A_ i₀
    (fun (x:Bits (n*r)) i=> r9 x i p.1.castSucc*cu x i p.2) (H p)
  have HA:=wF (fun (x:Bits (n*r)) (p:Fin n×Fin r)=> we x p.1 p.2) HS
  convert HA using 1
  simp only [oB,ZaL,Zan]
lemma Qo {n r:ℕ} (hn:0 < n) (hr:0 < r) (q:ℕ):
    aj (fun x:Bits (n*r)=> fun p:Fin n×Fin q=> oC q x p.1 p.2)
      (ka n r q):=by
  let i₀:Fin (n*r):=⟨0,by positivity⟩
  have H (p:Fin n×Fin q) (i:Fin n):=hp_mul
    (hp_map (HX hn hr i) (fun _:Unit=> p.1.castSucc))
    (hp_const i₀ (Zay i.val p.2.val))
  have HS (p:Fin n×Fin q):=A_ i₀
    (fun (x:Bits (n*r)) i=> r9 x i p.1.castSucc*Zay i.val p.2.val) (H p)
  have HA:=wF (fun (x:Bits (n*r)) (p:Fin n×Fin q)=> oC q x p.1 p.2) HS
  convert HA using 1
  simp only [ka,ZaL,Zan]
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
lemma We {n r:ℕ} (hn:0 < n) (hr:0 < r):
    aj (@b6 n r) (oB n r):=
  hp_map (YF hn hr) (finProdFinEquiv:Fin n×Fin r ≃ Fin (n*r)).symm
lemma AV {n r:ℕ} (hn:0 < n) (hr:0 < r) (q:ℕ):
    aj (@fN n r q) (ka n r q):=
  hp_map (Qo hn hr q) (finProdFinEquiv:Fin n×Fin q ≃ Fin (n*q)).symm
end
section
open BooleanPrograms
end
section
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
end
section
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open BooleanPrograms
lemma clean_finiteComputedXorCircuit {W:Type} [Fintype W] {a b s:ℕ}
    (input:Fin a → W) (target:W → Option (Fin b)) (f:Bits a → Bits b)
    (hd:∀ k,target (input k)=none) (hf:aj f s):
    ∃ C:Circuit (Zaa W) (Zaa W),
      circuitSize C ≤ 27*Zaa W+62*(Zaa W*(s+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (o1 input target f hd):Op (Bits (Zaa W))):=
  clean_computedXorWireCircuit _ _ f _ hf
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma DN {n q:ℕ} (hn:0 < n) (hq:0 < q):
    aj (@q2 n q) (iO n q):=by
  let i₀:Fin (n*q):=⟨0,by positivity⟩
  have H (p:Fin (n*q)) (j:Fin n):=hp_mul
    (hp_bitsEqual_const (q:=q) i₀ (fun l=> finProdFinEquiv (j,l))
      (au q (finProdFinEquiv.symm p).1.val))
    (hp_const i₀ (Zay j.val (finProdFinEquiv.symm p).2.val))
  have HS (p:Fin (n*q)):=A_ i₀
    (fun (x:Bits (n*q)) j=> mZ (cu x j)
      (au q (finProdFinEquiv.symm p).1.val)*Zay j.val (finProdFinEquiv.symm p).2.val) (H p)
  have HA:=wF (fun (x:Bits (n*q)) (p:Fin (n*q))=> q2 x p) HS
  convert HA using 1 <;> simp only [iO,Zan] <;> ring
end
section
open BooleanPrograms
lemma Yf {n r q:ℕ} (hn:0 < n) (hr:0 < r):
    aj (@qN n r q) (ob n r q):=by
  let i₀:Fin (n*r+n*q):=⟨0,by positivity⟩
  have H (p:Fin (n*r)):=hp_map
    (Un i₀ (fun a:Fin n×Fin r=> (finProdFinEquiv a).castAdd (n*q))
      (fun k:Fin q=> (finProdFinEquiv ((finProdFinEquiv.symm p).1,k)).natAdd (n*r)))
    (fun _:Unit=> (finProdFinEquiv.symm p).2)
  have HA:=wF (fun (z:Bits (n*r+n*q)) (p:Fin (n*r))=> qN z p) H
  convert HA using 1 <;> simp only [ob,Zan] <;> ring
end
section
open BooleanPrograms
lemma YU (a b:ℕ):aj (wA a b) 0:=hp_wire (Fin.castAdd b)
lemma Zp (a b:ℕ):aj (wB a b) 0:=hp_wire (Fin.natAdd a)
end
section
open BooleanPrograms
lemma MB {n q:ℕ} (hn:0 < n) (hq:0 < q):
    aj (@i9 n q) (iO n q+mG n q):=by
  have Hinv:=hp_comp (YU (n*q) (n*q)) (DN hn hq)
  have Hpair:=KF _ _ Hinv (Zp (n*q) (n*q))
  have H:=hp_comp Hpair (DM hn hq)
  convert H using 1 <;> first | rfl | omega
lemma F8 {n r q:ℕ} (hn:0 < n) (hr:0 < r) (hq:0 < q):
    aj (@la n r q) (iO n q+ob n r q):=by
  have Hinv:=hp_comp (Zp (n*r) (n*q)) (DN hn hq)
  have Hpair:=KF _ _ (YU (n*r) (n*q)) Hinv
  have H:=hp_comp Hpair (Yf hn hr)
  convert H using 1 <;> first | rfl | omega
end
section
open BooleanPrograms
attribute [-simp] Fin.natAdd_eq_addNat
end
section
open BooleanPrograms
lemma Y2 {n r q:ℕ} (hn:0 < n) (hr:0 < r):
    aj (@vj n r q) (oB n r+ka n r q):=by
  exact KF _ _ (We hn hr) (AV hn hr q)
lemma N0 {n r q:ℕ} (hn:0 < n) (hr:0 < r) (hq:0 < q):
    aj (@jz n r q)
      (iO n q+ob n r q+ka n r q):=by
  have H:=hp_comp (F8 hn hr hq) (AV hn hr q)
  convert H using 1 <;> first | rfl | omega
end
section
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
lemma QJ (n r q:ℕ):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ 27*aD n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (nP n r q):Op (Bits (aD n r q))):=by
  have H:=clean_booleanInvolutionCircuit (tp n r q)
    (wordCosetSwapBits_involutive n r q) (hp_wire (fun i=> Zaf _ (wordCosetSwapWire ((Zaf _).symm i))))
  simpa only [Zdz,ZbG,nP] using H
end
section
open BooleanPrograms
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
end
section
end
section
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
end
section
end
section
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open BooleanPrograms
lemma MT (n r:ℕ) (hn:0 < n) (accuracy:ℕ):
    ∃ (V:Zab (Bits (aD n r (qubits n+1))) ℂ)
      (C:Circuit (aD n r (qubits n+1)) (aD n r (qubits n+1))),
      circuitSize C ≤ aD n r (qubits n+1)+lk n (2*n) accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aD n r (qubits n+1)))) ∧
      ∀ x y,‖(V:Op (Bits (aD n r (qubits n+1)))) x y-
        (kc n r hn:Op (Bits (aD n r (qubits n+1)))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=
  exists_cleanLiftApproximation (f3 (uB n r (qubits n+1))) _ _ (by positivity)
    (KB n (2*n) (qubits n+1) accuracy (uV hn)
      (kB hn).1 (kB hn).2)
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma hp_tableauPrefixGridBit {n q:ℕ} (hn:0 < n) (hq:0 < q) (t:ℕ) (c:ℕ×ℕ):
    aj (fun x:Bits (n*(q+q))=> fun _:Unit=> se t c x)
      (n*(2*(q+q)+11)+3):=by
  let i₀:Fin (n*(q+q)):=⟨0,by positivity⟩
  have H (j:Fin n):=hp_mul (hp_const i₀ (decide (j.val < t)))
    (hp_bitsEqual_const i₀ (fun k=> finProdFinEquiv (j,k)) (eh q c))
  have HS:=A_ i₀
    (fun (x:Bits (n*(q+q))) j=> decide (j.val < t)*
      mZ (fun k=> x (finProdFinEquiv (j,k))) (eh q c)) H
  convert HS using 1 <;> first | rfl | (norm_num only [Zan];ring)
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Td {B:ℕ} (hB:0 < B) (q:ℕ):
    aj (@uC B q) ((q+q)*(B*B*10+3)):=by
  let i₀:mP B:=.inl (⟨0,hB⟩,⟨0,hB⟩)
  have H (k:Fin (q+q)) (c:HookGrid B):=hp_mul
    (hp_mul (hp_wire (fun _:Unit=> (.inr c:mP B)))
      (hp_neg (hp_wire (fun _:Unit=> (.inl c:mP B)))))
    (hp_const i₀ (eh q (c.1.val,c.2.val) k))
  have HS (k:Fin (q+q)):=A_ i₀
    (fun (x:mP B → Bool) c=> tableauDifferenceCell x c*eh q (c.1.val,c.2.val) k) (H k)
  have HA:=wF (fun (x:mP B → Bool) (k:Fin (q+q))=> uC q x k) HS
  convert HA using 1 <;> first | rfl | (norm_num only [Zan,ZaL] <;> ring)
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma Tc {n q:ℕ} (hn:0 < n) (hq:0 < q):
    aj (@ld n q)
      (Zaa (dB n)*(n*(4*q+11)+3)):=by
  apply wF
  intro c
  cases c with
  | inl c=>
    have H:=hp_tableauPrefixGridBit hn hq c.1.val
      (((finProdFinEquiv:Fin (c.1.val+1)×Fin (c.1.val+1) ≃ _).symm c.2).1.val,
       ((finProdFinEquiv:Fin (c.1.val+1)×Fin (c.1.val+1) ≃ _).symm c.2).2.val)
    convert H using 1 <;> first | rfl | ring
  | inr c=>
    have H:=hp_tableauPrefixGridBit hn hq (c.1.val+1)
      (((finProdFinEquiv:Fin (c.1.val+1)×Fin (c.1.val+1) ≃ _).symm c.2).1.val,
       ((finProdFinEquiv:Fin (c.1.val+1)×Fin (c.1.val+1) ≃ _).symm c.2).2.val)
    convert H using 1 <;> first | rfl | ring
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma Tb (n q:ℕ):
    aj (@ni n q) (n*(q+q)*((q+q)*(n*n*10+3))):=by
  have H (p:Fin (n*(q+q))):=hp_map
    (hp_comp (hp_wire (Zbd
      (fun c:HookGrid ((finProdFinEquiv.symm p).1.val+1)=>
        (.inl ⟨(finProdFinEquiv.symm p).1,finProdFinEquiv c⟩:dB n))
      (fun c=> .inr ⟨(finProdFinEquiv.symm p).1,finProdFinEquiv c⟩)))
      (Td (show 0 < (finProdFinEquiv.symm p).1.val+1 by omega) q))
    (fun _:Unit=> (finProdFinEquiv.symm p).2)
  have HB (p:Fin (n*(q+q))):
      aj (fun x:dB n → Bool=> fun _:Unit=> ni q x p)
        ((q+q)*(n*n*10+3)):=by
    apply hp_mono (by convert H p using 1 <;> first | rfl | omega)
    have hj:(finProdFinEquiv.symm p).1.val+1 ≤ n:=Zbk (finProdFinEquiv.symm p).1.isLt
    have hs:=Zgg hj
    simpa only [zero_add] using ZbD (q+q) (Zek (ZcB 10 hs) 3)
  have HA:=wF (fun (x:dB n → Bool) (p:Fin (n*(q+q)))=> ni q x p) HB
  simpa only [Zan] using HA
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
lemma O7 (a b:ℕ):Nat.dist a b ≤ max a b:=by
  rw [Nat.dist_eq_max_sub_min]
  exact ZcC _ _
end
section
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma A7 {B:ℕ} (x:HookGrid B → Bool) (i:Fin B):r4 x i ≤ 2*B+1:=by
  unfold r4
  have hi:=i.isLt
  omega
lemma stripGridNodeWord_value {B L:ℕ} (x:HookGrid B → Bool) (i:Fin B)
    (ZY:2*B+1 < 2^L):af (tv (L:=L) x i)=r4 x i:=by
  have hr:pr x i ≤ B:=A1 _
  have hrow:af (rQ (L:=L) x i)=pr x i:=
    dL (by omega)
  have hconst:af (au L (B+i.val))=B+i.val:=bL (by have hi:=i.isLt;omega)
  have hh:=WordOp.xj .subtract (au L (B+i.val)) (rQ (L:=L) x i) (by
    change af (rQ x i) ≤ af (au L (B+i.val))
    rw [hrow,hconst]
    omega)
  change af (tv x i)=
    (af (au L (B+i.val))-af (rQ x i)) % 2^L at hh
  rw [hconst,hrow,Zbj (by have hi:=i.isLt;omega)] at hh
  exact hh
lemma M9 (B L:ℕ) (hL:0 < L) (i:Fin B):
    aj (fun x=>tv (L:=L) x i) (lg B L):=by
  have hc:=w4 (i,i) L (B+i.val)
  have hr:=E3 (r:=L) (i,i) (fun j:Fin B=> (i,j))
  have hh:=wJ hL .subtract _ _ hc hr
  apply hp_mono hh
  have hbound:=WordOp.x6 L .subtract
  unfold lg
  omega
end
section
end
section
end
section
open BooleanPrograms
lemma Pk {a:Type*} [Fintype a] (f:a → ℕ) (i:a):
    (∏ j:a,if j=i then 1 else f j)=∏ j ∈ Finset.univ.erase i,f j:=by
  rw [← Finset.prod_erase (s:=ZbI) (a:=i) (f:=fun j=>if j=i then 1 else f j) (if_pos rfl)]
  apply ZeJ rfl
  intro j hj
  exact if_neg (Finset.mem_erase.mp hj).1
lemma Dz {B:ℕ} (x:jh B → Bool) (i:Fin B):
    (∏ p:Fin (B+1)×Fin B,iF x i p)=fP x i:=by
  rw [Fintype.prod_prod_type,Fin.prod_univ_succ]
  simp only [iF,ZeR,Zeu]
  have hrow (k:Fin B):(∏ j:Fin B,if k=i ∨ j=k then 1 else Nat.dist (mi x j) (mi x k))=
      if k=i then 1 else dO (mi x) k:=by
    by_cases hk:k=i
    · simp only [hk,true_or,if_true,Finset.prod_const_one]
    · simp only [hk,false_or,if_false]
      have hh:=Pk (fun j=>Nat.dist (mi x j) (mi x k)) k
      unfold dO
      rw [show Zdu (Fin B)=instDecidableEqFin B from ZcR _ _] at hh ⊢
      exact hh
  simp only [hrow]
  unfold fP i8 iP
  congr 1
  have hh:=Pk (dO (mi x)) i
  rw [show Zdu (Fin B)=instDecidableEqFin B from ZcR _ _] at hh ⊢
  exact hh
lemma Cx {B:ℕ} (x:jh B → Bool) (i:Fin B)
    (p:Fin (B+1)×Fin B):iF x i p ≤ 2*B+1:=by
  rcases p with ⟨k,j⟩
  cases k using ZbQ with
  | zero=> exact (O7 _ _).trans (max_le (A7 _ j) (A7 _ i))
  | succ k=>
    simp only [iF,Zeu]
    split_ifs
    · omega
    · exact (O7 _ _).trans (max_le (A7 _ j) (A7 _ k))
lemma Nu {B:ℕ} (x:jh B → Bool) (i:Fin B):
    fP x i ≤ (2*B+1)^(B*(B+1)):=by
  rw [← Dz]
  calc
    _ ≤ ∏ _p:Fin (B+1)×Fin B,(2*B+1):=ZfW (by intro p _;exact ZaE _)
      (by intro p _;exact Cx x i p)
    _=_:=by simp only [Finset.prod_const,ZbY,ZaL,Zan]; congr 1;ring
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma maxWord_value {q:ℕ} (a b:Fin q → Bool):
    af (tz a b)=max (af a) (af b):=by
  by_cases h:kS a b=true
  · have hw:tz a b=b:=by funext j;exact if_pos h
    rw [hw,max_eq_right ((xb a b).mp h).le]
  · have hw:tz a b=a:=by funext j;exact if_neg h
    have hba:af b ≤ af a:=by
      have hn:¬af a < af b:=fun hh=> h ((xb a b).mpr hh)
      omega
    rw [hw,max_eq_left hba]
lemma aay {ι:Type} (i₀:ι) {q:ℕ} (a b:Fin q → ι):
    aj (fun x=> tz (fun j=> x (a j)) (fun j=> x (b j))) (q*(11*q+7)):=by
  have hcmp:=yQ i₀ a b
  have H (j:Fin q):=wH hcmp (hp_wire (fun _:Unit=> b j))
    (hp_wire (fun _:Unit=> a j))
  convert x8 (fun x j=> tz (fun k=> x (a k)) (fun k=> x (b k)) j) H using 1 <;> ring
lemma B6 {q:ℕ} (a b:Fin q → Bool):
    af (mO a b)=Nat.dist (af a) (af b):=by
  have hh:=WordOp.xj .subtract (tz a b) (sX a b) (by
    change af (sX a b) ≤ af (tz a b)
    rw [NU,maxWord_value]
    exact min_le_max)
  change af (mO a b)=
    (af (tz a b)-af (sX a b)) % 2^q at hh
  rw [Zbj ((ZcC _ _).trans_lt (cX (tz a b))),
    maxWord_value,NU,← Nat.dist_eq_max_sub_min] at hh
  exact hh
lemma RU {ι:Type} (i₀:ι) {q:ℕ} (hq:0 < q) (a b:Fin q → ι):
    aj (fun x=> mO (fun j=>x (a j)) (fun j=>x (b j)))
      (2*(q*(11*q+7))+eZ q):=by
  have hh:=wJ hq .subtract _ _ (aay i₀ a b) (YK i₀ a b)
  apply hp_mono hh
  have hc:=WordOp.x6 q .subtract
  omega
end BooleanPrograms
end
section
namespace BooleanPrograms
lemma Bu {ι:Type} {L sp sq:ℕ} (hL:0 < L)
    (p q:(ι → Bool) → Fin L → Bool) (hp:aj p sp) (hq:aj q sq):
    aj (fun x=>mO (p x) (q x))
      (sp+sq+2*(L*(11*L+7))+eZ L):=by
  have hh:=hp_comp (xi hp hq)
    (RU (Zaq (⟨0,hL⟩:Fin L)) hL Zaq Zar)
  convert hh using 1 <;> first | rfl | omega
end BooleanPrograms
end
section
open BooleanPrograms
lemma stripLowerNodeWord_value {B L:ℕ} (x:jh B → Bool) (i:Fin B)
    (ZY:2*B+1 < 2^L):af (s7 (L:=L) x i)=vY x i:=
  stripGridNodeWord_value _ _ ZY
lemma Ae {B L:ℕ} (x:jh B → Bool) (i:Fin B)
    (ZY:2*B+1 < 2^L):af (oE (L:=L) x i)=mi x i:=
  stripGridNodeWord_value _ _ ZY
lemma stripWeightFactorWord_value {B L:ℕ} (x:jh B → Bool) (i:Fin B)
    (p:Fin (B+1)×Fin B) (ZY:2*B+1 < 2^L):
    af (lf (L:=L) x i p)=iF x i p:=by
  rcases p with ⟨k,j⟩
  cases k using ZbQ with
  | zero=>
    simp only [lf,iF,ZeR,B6,
      stripLowerNodeWord_value x j ZY,Ae x i ZY]
  | succ k=>
    simp only [lf,iF,Zeu]
    split_ifs
    · exact bL (by omega)
    · rw [B6,Ae x j ZY,Ae x k ZY]
lemma Wi (B L:ℕ) (hL:0 < L) (i:Fin B):
    aj (fun x=>s7 (L:=L) x i) (lg B L):=by
  have hh:=hp_comp (hp_wire (Zaq:HookGrid B → jh B)) (M9 B L hL i)
  simpa only [ZbC,s7,ZbR] using hh
lemma CY (B L:ℕ) (hL:0 < L) (i:Fin B):
    aj (fun x=>oE (L:=L) x i) (lg B L):=by
  have hh:=hp_comp (hp_wire (Zar:HookGrid B → jh B)) (M9 B L hL i)
  simpa only [ZbC,oE,ZbR] using hh
lemma Te (B L:ℕ) (hL:0 < L) (i:Fin B) (p:Fin (B+1)×Fin B):
    aj (fun x=>lf (L:=L) x i p) (jA B L):=by
  rcases p with ⟨k,j⟩
  cases k using ZbQ with
  | zero=>
    have hh:=Bu hL _ _ (Wi B L hL j) (CY B L hL i)
    apply hp_mono hh
    unfold jA
    omega
  | succ k=>
    by_cases acb:k=i ∨ j=k
    · have he:(fun x=>lf (L:=L) x i (k.succ,j))=
        fun _:jh B → Bool=>au L 1:=by
        funext x
        exact if_pos acb
      rw [he]
      apply hp_mono (w4 (Zaq (i,i):jh B) L 1)
      unfold jA
      omega
    · have he:(fun x=>lf (L:=L) x i (k.succ,j))=
        fun x=>mO (oE (L:=L) x j) (oE x k):=by
        funext x
        exact if_neg acb
      rw [he]
      have hh:=Bu hL _ _ (CY B L hL j) (CY B L hL k)
      apply hp_mono hh
      unfold jA
      omega
end
section
lemma HK (M t:ℕ):M^t < 2^(M*t+1):=by
  have hp:M^t ≤ (2^M)^t:=ZdY Nat.lt_two_pow_self.le t
  rw [← pow_mul] at hp
  exact hp.trans_lt (Zcr (by omega) (by omega))
end
section
lemma xT (B:ℕ):0 < dM B:=by
  unfold dM
  omega
lemma Hm (B:ℕ):2*B+1 < 2^dM B:=by
  have hh:2*B+1 ≤ dM B:=by
    have hm:=ZbD (2*B+1) (show 1 ≤ B*(B+1)+1 by omega)
    simp only [Nat.mul_one] at hm
    unfold dM
    omega
  exact (Zdk (n:=2*B+1)).trans_le (Zbo (by omega) hh)
lemma Gm (B:ℕ):(2*B+1)^((B+1)*B) < 2^dM B:=by
  have hh:(2*B+1)^((B+1)*B) ≤ (2*B+1)^(B*(B+1)+1):=
    Zbo (by omega) (by nlinarith)
  exact hh.trans_lt (HK _ _)
lemma KV (B:ℕ):B*(2*B+1)^(B*(B+1)) < 2^dM B:=by
  have hh:B*(2*B+1)^(B*(B+1)) ≤ (2*B+1)^(B*(B+1)+1):=by
    rw [pow_succ]
    calc
      _ ≤ (2*B+1)*(2*B+1)^(B*(B+1)):=ZcB _ (by omega)
      _=_:=Zbn _ _
  exact hh.trans_lt (HK _ _)
end
section
set_option maxHeartbeats 400000
open BooleanPrograms
lemma BR {B:ℕ} (x:jh B → Bool) (i:Fin B):
    af (mD x i)=fP x i:=by
  have hfactor (j:uw B):
      af (fun t=>nt x i (j,t))=iF x i (finProdFinEquiv.symm j):=
    stripWeightFactorWord_value (B:=B) (L:=dM B) x i (finProdFinEquiv.symm j) (Hm B)
  have hh:=Fz (nt x i) (2*B+1) (by omega)
    (xT B) (Gm B)
    (by intro j;rw [hfactor];exact Cx x i _)
  rw [show mD x i=tx (nt x i) from rfl,hh]
  simp only [hfactor]
  rw [← Dz x i]
  exact Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _=>rfl)
lemma RP (B:ℕ) (hB:0 < B) (i:Fin B):
    aj (fun x=>mD x i) (pK B):=by
  have H (p:uw B×Fin (dM B)):=hp_map
    (Te B (dM B) (xT B) i (finProdFinEquiv.symm p.1))
      (fun _:Unit=>p.2)
  have hfactor:=wF (fun x=>nt x i) H
  have hh:=hp_comp hfactor (RQ ((B+1)*B) (dM B) (by positivity) (xT B))
  convert hh using 1
  · rfl
  · simp only [ZaL,Zan]
    rfl
lemma stripPartialWeightWord_value {B:ℕ} (S:Finset (Fin B)) (x:jh B → Bool):
    af (rj S x)=∑ i∈S,fP x i:=by
  have hh:=KU S (fun p=>mD x p.1 p.2)
    ((2*B+1)^(B*(B+1))) (KV B)
    (by intro i;rw [BR];exact Nu x i)
  simpa only [rj,BR] using hh
lemma RO (B:ℕ) (hB:0 < B) (S:Finset (Fin B)):
    aj (rj S) (m2 B):=by
  have H (p:Fin B×Fin (dM B)):=hp_map (RP B hB p.1) (fun _:Unit=>p.2)
  have hwords:=wF (fun x (p:Fin B×Fin (dM B))=>mD x p.1 p.2) H
  have hh:=hp_comp hwords (UJ S hB (xT B))
  convert hh using 1
  · rfl
  · simp only [ZaL,Zan]
    rfl
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma Kr {B:ℕ} (S:Finset (Fin B)) (x:Bits (B*B+B*B)):
    af (qd S x)=∑ i∈S,uI x i:=
  stripPartialWeightWord_value S (sN x)
lemma N3 (B:ℕ) (hB:0 < B) (S:Finset (Fin B)):
    aj (qd S) (m2 B):=by
  have hh:=hp_comp (hp_wire (stripGridInputWire B)) (RO B hB S)
  convert hh using 1 <;> first | rfl | omega
end
section
open Matrix
open scoped ComplexConjugate ENNReal
open BooleanPrograms
lemma TE (B:ℕ) (hB:0 < B) (r:ℕ):
    ∃ (V:Zab (Bits (dU B)) ℂ)
      (C:Circuit (dU B) (dU B)),
      circuitSize C ≤ rn B r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (dU B))) ∧
      ∀ x y,‖(V:Op (Bits (dU B))) x y-
        (lh B hB:Op (Bits (dU B))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  exact xG (a:=B*B+B*B) (by positivity)
    (aM B) (⟨0,hB⟩:Fin B) uI qd
    (xT B) (N3 B hB) Kr r
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped ComplexConjugate ENNReal
open BooleanPrograms
variable {ι:Type} {F n L r:ι → ℕ}
end
section
open BooleanPrograms
lemma Tf (B q:ℕ) (hq:0 < q):
    aj (@uD B q) (qb B q):=by
  have H (p:Fin B×Fin q):=hp_map
    (E3 (r:=q) (Zar (⟨0,hq⟩:Fin q):qZ B q) (fun j:Fin B=>Zaq (p.1,j)))
    (fun _:Unit=>p.2)
  have hh:=wF (@uD B q) H
  simpa only [ZaL,Zan,qb] using hh
lemma Mz (B q:ℕ) (hq:0 < q):
    aj (@g2 B q) (s8 B q):=by
  have hh:=hp_comp (xi (Tf B q hq)
    (hp_wire (Zar:Fin q → qZ B q)))
    (Un (Zar (⟨0,hq⟩:Fin q)) (Zaq:Fin B×Fin q → Sum (Fin B×Fin q) (Fin q)) Zar)
  convert hh using 1 <;> first | rfl | omega
lemma Qr (B q:ℕ) (hq:0 < q):
    aj (@ma B q) (ki B q):=by
  have hh:=wJ hq .subtract _ _ (Mz B q hq)
    (w4 (Zar (⟨0,hq⟩:Fin q):qZ B q) q 1)
  apply hp_mono hh
  have hc:=WordOp.x6 q .subtract
  unfold ki
  omega
end
section
open BooleanPrograms
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma N1 (B:ℕ):
    aj (jB B) (ki B (aC B)):=by
  let wire:qZ B (aC B) → Fin (B*B+aC B):=
    Zbd (fun c=>(finProdFinEquiv c).castAdd (aC B)) (fun j=>j.natAdd (B*B))
  have hh:=hp_comp (hp_wire wire) (Qr B (aC B) (by dsimp only [aC];omega))
  convert hh using 1 <;> first | rfl | omega
lemma On (B:ℕ):
    ∃ C:Circuit (bA B) (bA B),
      circuitSize C ≤ 27*bA B+62*(bA B*(ki B (aC B)+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (pI B):Op (Bits (bA B))):=
  clean_computedXorWireCircuit (pJ B) (fA B)
    (jB B) (stripStepColumn_disjoint B) (N1 B)
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma QM (B:ℕ):
    ∃ C:Circuit (bA B) (bA B),
      circuitSize C ≤ 27*bA B+62*(bA B*((B*B)*(2*(aC B+aC B)+3)+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (nT B):Op (Bits (bA B))):=
  clean_computedXorWireCircuit (qR B) (kX B)
    (mn (jR B)) (stripStepGrid_disjoint B) (Yd _ (by dsimp only [aC];omega))
end
section
open Matrix
open scoped ComplexConjugate
lemma MV (B:ℕ):
    ∃ C:Circuit (bA B) (bA B),circuitSize C ≤ 275*bA B ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (pq B):Op (Bits (bA B))):=
  clean_parallelXorWireCircuit _ (tX _ _ (stripStepRowCopySource_clean B))
lemma LJ (B:ℕ):
    ∃ C:Circuit (bA B) (bA B),circuitSize C ≤ 275*bA B ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (oY B):Op (Bits (bA B))):=
  clean_parallelXorWireCircuit _ (tX _ _ (stripStepRowClearSource_clean B))
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma Ky (B:ℕ):
    ∃ C:Circuit (bA B) (bA B),
      circuitSize C ≤ lU B ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (gh B):Op (Bits (bA B))):=by
  let factors:List (Zab (Bits (bA B)) ℂ):=
    [ah (oY B),ah (nT B),
      ah (pI B),ah (pq B)]
  have hf:∀ U∈factors,∃ C:Circuit (bA B) (bA B),
      circuitSize C ≤ gx B ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(U:Op (Bits (bA B))):=by
    intro U hU
    simp only [factors,Zca,Zcj,or_false] at hU
    rcases hU with rfl|rfl|rfl|rfl
    · obtain ⟨C,hs,ho,hc⟩:=LJ B
      exact ⟨C,hs.trans (by unfold gx;omega),ho,hc⟩
    · obtain ⟨C,hs,ho,hc⟩:=QM B
      exact ⟨C,hs.trans (by unfold gx;omega),ho,hc⟩
    · obtain ⟨C,hs,ho,hc⟩:=On B
      exact ⟨C,hs.trans (by unfold gx;omega),ho,hc⟩
    · obtain ⟨C,hs,ho,hc⟩:=MV B
      exact ⟨C,hs.trans (by unfold gx;omega),ho,hc⟩
  obtain ⟨C,hs,ho,hc⟩:=yc factors (gx B) hf
  have hp:factors.prod=ah (gh B):=by
    apply ZaC
    simp only [factors,Zcc,ZbN,mul_one,ZbA,kT]
    congr 1
  rw [hp] at hc
  exact ⟨C,by simpa only [lU,factors,ZaD,Zbp] using hs,ho,hc⟩
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma QN (B:ℕ) (hB:0 < B) (r:ℕ):
    ∃ (V:Zab (Bits (bA B)) ℂ) (C:Circuit (bA B) (bA B)),
      circuitSize C ≤ lJ B r ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bA B))) ∧
      ∀ x y,‖(V:Op (Bits (bA B))) x y-
        (nB B hB:Op (Bits (bA B))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  let e:=jP (B*B+B*B) (aC B) (aC B) (aC B)
  obtain ⟨V0,C0,hs0,ho0,hc0,he0⟩:=exists_cleanLiftApproximation e (lh B hB)
    (((2:ℝ)^r)⁻¹) (by positivity) (TE B hB r)
  obtain ⟨D,hsD,hoD,hcD⟩:=Ky B
  let P:=ah (gh B)
  let V:=P*V0
  let C:=b8 C0 D
  have hc:circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bA B))):=
    composeCircuit_clean_intertwines C0 D ho0 V0 P hc0 hcD
  refine ⟨V,C,?_,wE C0 D ho0 hoD,hc,?_⟩
  · rw [show circuitSize C=circuitSize C0+circuitSize D from wN C0 D]
    exact Zdv hs0 hsD
  · intro x y
    change ‖((P:Op (Bits (bA B)))*V0) x y-
      ((P:Op (Bits (bA B)))*aP e (lh B hB)) x y‖ ≤ _
    rw [l7,l7]
    exact he0 _ _
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped ComplexConjugate ENNReal
open BooleanPrograms
variable {ι:Type} {F n q r:ι → ℕ}
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma Pz (B N:ℕ) (hB:0 < B) (r:ℕ):
    ∃ (V:Zab (Bits (bq B N)) ℂ)
      (C:Circuit (bq B N) (bq B N)),
      circuitSize C ≤ k6 B N r ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bq B N))) ∧
      ∀ x y,‖(V:Op (Bits (bq B N))) x y-
        (gd B N hB:Op (Bits (bq B N))) x y‖ ≤ ((2:ℝ)^r)⁻¹:=by
  let p:=r+(bq B N+2)*N
  have hf:∀ U∈pb B N hB,
      ∃ (V:Zab (Bits (bq B N)) ℂ)
        (C:Circuit (bq B N) (bq B N)),
        circuitSize C ≤ bq B N+lJ B p ∧
        (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bq B N))) ∧
        ∀ x y,‖(V:Op (Bits (bq B N))) x y-(U:Op (Bits (bq B N))) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    intro U hU
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hU
    exact exists_cleanLiftApproximation (stripPathArenaSelection j) (nB B hB)
      (((2:ℝ)^p)⁻¹) (by positivity) (QN B hB p)
  obtain ⟨V,C,hs,ho,hc,he⟩:=an (pb B N hB)
    (bq B N+lJ B p) (((2:ℝ)^p)⁻¹) (by positivity) hf
  have hlen:(pb B N hB).length=N:=by simp only [pb,ZdW]
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [hlen,k6,p] using hs
  · intro x y
    exact (he x y).trans (by simpa only [hlen,p] using unitaryProduct_precision_factor (bq B N) N r)
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped ComplexConjugate ENNReal
variable {ι:Type} {F B N r:ι → ℕ}
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
set_option maxHeartbeats 800000
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open GTAlternating.Bases
end
section
set_option maxHeartbeats 800000
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
set_option maxHeartbeats 800000
open Matrix
open GTAlternating.Bases BooleanPrograms
end
section
open Matrix
open GTAlternating.Bases BooleanPrograms
end
section
end
section
open Matrix
open BooleanPrograms
lemma Sg {I J K:Type} [Fintype I] [Fintype J] [Fintype K] {s:ℕ}
    (g:(J → Bool) → I → Bool) (hg:aj g s):
    ∃ C:Circuit (Zaa (dR I J K)) (Zaa (dR I J K)),
      circuitSize C ≤ 27*Zaa (dR I J K)+62*(Zaa (dR I J K)*(s+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (q6 (K:=K) g):Op (Bits (Zaa (dR I J K)))):=by
  have Hread:=hp_comp (hp_wire (fun j:J=> Zaf J j)) hg
  have H:aj (iZ g) s:=by
    convert hp_map Hread (Zaf I).symm using 1 <;> first | rfl | omega
  exact clean_finiteComputedXorCircuit vL vw (iZ g) blockRecover_disjoint H
end
section
open Matrix
open BooleanPrograms
lemma clean_finiteEncodingSwitch {I J K:Type} [Fintype I] [Fintype J] [Fintype K] {sf sg:ℕ}
    (f:(I → Bool) → J → Bool) (g:(J → Bool) → I → Bool)
    (hf:aj f sf) (hg:aj g sg):
    ∃ C:Circuit (Zaa (dR I J K)) (Zaa (dR I J K)),
      circuitSize C ≤
        (27*Zaa (dR I J K)+62*(Zaa (dR I J K)*(sf+4)))+
        (27*Zaa (dR I J K)+62*(Zaa (dR I J K)*(sg+4))) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (pV (K:=K) f g):Op (Bits (Zaa (dR I J K)))):=by
  obtain ⟨C,hsC,hoC,hcC⟩:=clean_blockXorFiniteCircuit (K:=K) f hf
  obtain ⟨D,hsD,hoD,hcD⟩:=Sg (K:=K) g hg
  refine ⟨b8 C D,?_,wE C D hoC hoD,?_⟩
  · rw [wN]
    exact Zdv hsC hsD
  · have H:=composeCircuit_clean_intertwines C D hoC _ _ hcC hcD
    simpa only [kT,pV] using H
end
section
lemma NaturalPolynomialBound.comp {I J:Type} {B:I → ℕ} {F f:J → ℕ}
    (hf:NaturalPolynomialBound F f) (g:I → J) (hF:NaturalPolynomialBound B (fun x=> F (g x))):
    NaturalPolynomialBound B (fun x=> f (g x)):=by
  obtain ⟨c,K,hf⟩:=hf
  obtain ⟨d,L,hF⟩:=hF
  refine ⟨c*d^K,L*K,?_⟩
  intro x
  calc
    _ ≤ c*(F (g x))^K:=hf (g x)
    _ ≤ c*(d*(B x)^L)^K:=ZbD _ (ZdY (hF x) K)
    _=(c*d^K)*(B x)^(L*K):=by rw [mul_pow,pow_mul];ring
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma QL (n q:ℕ) (hn:0 < n) (hq:0 < q):
    ∃ C:Circuit (lx n q) (lx n q),
      circuitSize C ≤ nR n q ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (nQ n q):Op (Bits (lx n q))):=
  clean_finiteEncodingSwitch (K:=PEmpty) _ _ (Tc hn hq) (Tb n q)
end
section
open BooleanPrograms
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Z6 {B q:ℕ} (i₀:c9 B q) (hq:0 < q):
    aj (@wj B q) (Zaa (bG B q)*(2*q^2+12*q+10)):=by
  apply wF
  intro j
  cases j with
  | inl c=>
    exact hp_mono (hp_wire (fun _:Unit=> (.inl c:c9 B q))) (by omega)
  | inr j=>
    cases j with
    | inr c=> exact hp_mono (hp_const i₀ false) (by omega)
    | inl p=>
      have H:=wJ hq .add
        (fun (x:c9 B q → Bool) j=> x (.inr (p.1,j)))
        (fun _=> au q (mj p.1))
        (hp_wire (fun j=> (.inr (p.1,j):c9 B q)))
        (w4 i₀ q (mj p.1))
      have Hmux:=wH (hp_wire (fun _:Unit=> (.inl p.1:c9 B q)))
        (hp_map H (fun _:Unit=> p.2)) (hp_const i₀ (au q B p.2))
      convert hp_mono Hmux (show 0+(0+3*q+WordOp.cost q .add)+3+4 ≤ 2*q^2+12*q+10 by
        dsimp only [WordOp.cost];omega) using 1
      funext x u
      dsimp only [wj,framePack,ZaP,Zbt,Zbe]
      split_ifs <;> rfl
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma hp_maskedEarlier {B q:ℕ} (i₀:c9 B q) (c d:HookGrid B):
    aA (fun x:c9 B q → Bool=> o7 x c d) (11*q+5):=by
  have H:aA (fun x:c9 B q → Bool=>
      if cellCode d < cellCode c then kJ x d ≤ kJ x c
      else kJ x d < kJ x c) (11*q+4):=by
    by_cases h:cellCode d < cellCode c
    · simp only [if_pos h]
      have H:=hp_predicate_not (xF i₀
        (fun j=> (.inr (c,j):c9 B q)) (fun j=> (.inr (d,j):c9 B q)))
      exact hp_predicate_congr (by intro x;dsimp only [kJ];omega) H
    · simp only [if_neg h]
      exact hp_mono (xF i₀ (fun j=> (.inr (d,j):c9 B q))
        (fun j=> (.inr (c,j):c9 B q))) (by omega)
  have Hmask:=hp_predicate_and (yW (.inl d:c9 B q)) H
  convert Hmask using 1 <;> first | rfl | omega
lemma XI {B q:ℕ} (hB:0 < B) (c:HookGrid B):
    aj (fun x:c9 B q → Bool=> mW x c) (uY B q):=by
  let i₀:c9 B q:=.inl c
  have H:=wF (fun (x:c9 B q → Bool) (j:Fin (B*B))=>
    fc (o7 x c (codeCell j))) (fun j=> hp_maskedEarlier i₀ c (codeCell j))
  have Hcount:=hp_comp H (Ul (⟨0,by positivity⟩:Fin (B*B)) id)
  convert Hcount using 1
  · rfl
  · simp only [uY,Zan]
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma WV {B q:ℕ} (hB:0 < B):
    aj (fun x:c9 B q → Bool=> fun p:Fin (B*B)×Fin q=> iM x p.1 p.2)
      (pc B q):=by
  let c₀:HookGrid B:=(⟨0,hB⟩,⟨0,hB⟩)
  let i₀:c9 B q:=.inl c₀
  have H (j:Fin (B*B)) (k:Fin q) (c:HookGrid B):=
    hp_mul (hp_mul (hp_wire (fun _:Unit=> (.inl c:c9 B q)))
      (hp_map (XI hB c) (fun _:Unit=> j.castSucc)))
      (hp_wire (fun _:Unit=> (.inr (c,k):c9 B q)))
  have aen (p:Fin (B*B)×Fin q):=A_ i₀
    (fun (x:c9 B q → Bool) c=> x (.inl c)*mW x c p.1.castSucc*x (.inr (c,p.2)))
    (fun c=> H p.1 p.2 c)
  have Hall:=wF (fun (x:c9 B q → Bool) (p:Fin (B*B)×Fin q)=> iM x p.1 p.2) aen
  convert Hall using 1
  simp only [pc,HookGrid,ZaL,Zan]
  ring
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma hp_weylBasePredicate {B q:ℕ} (i₀:k2 B q) (p:Fin (B*B)×HookGrid B):
    aA (fun x:k2 B q → Bool=> ra x p) (11*q+4):=by
  have H:=hp_predicate_and (yW (.inl (.inl p.2):k2 B q))
    (xF i₀ (fun k=> (.inl (.inr (p.2,k)):k2 B q)) (fun k=> .inr (p.1,k)))
  convert H using 1 <;> first | rfl | omega
lemma Yc {B q:ℕ} (hB:0 < B):
    aj (@sD B q) (qg B q):=by
  let c₀:HookGrid B:=(⟨0,hB⟩,⟨0,hB⟩)
  let i₀:k2 B q:=.inl (.inl c₀)
  have Hinput:=xi (hp_wire (id:c9 B q → c9 B q)) (WV hB)
  have Hbase:=wF (fun (x:k2 B q → Bool) (p:Fin (B*B)×HookGrid B)=>
    fc (ra x p)) (fun p=> hp_weylBasePredicate i₀ p)
  have Hout:=xi (hp_wire (fun p:Fin (B*B)×Fin q=> (.inr p:k2 B q))) Hbase
  have H:=hp_comp Hinput Hout
  convert H using 1
  · rfl
  · simp only [qg,HookGrid,ZaL,Zan]
    ring
end HookContent
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Km {n r:ℕ} (hn:0 < n):
    aj (fE (r:=r) hn)
      (bo n r*(HookContent.tableauWeylDataCost n r+3)):=by
  let c₀:HookGrid n:=(⟨0,hn⟩,⟨0,hn⟩)
  let i₀:HookContent.SlotFrameInput n r:=.inl c₀
  have hc (b:Bool):aj (fun _:HookContent.SlotFrameInput n r → Bool=> fun _:Unit=> b)
      (HookContent.tableauWeylDataCost n r+3):=hp_mono (hp_const i₀ b) (by omega)
  have hw (j:HookContent.TableauWeylOutput n r):
      aj (fun x:HookContent.SlotFrameInput n r → Bool=> fun _:Unit=> HookContent.tableauWeylData x j)
        (HookContent.tableauWeylDataCost n r+3):=
    hp_mono (hp_map (HookContent.Yc (q:=r) hn) (fun _:Unit=> j)) (by omega)
  apply wF
  intro w
  rcases w with w|w
  · rcases w with i|(i|(i|(i|(v|i))))
    · exact hc false
    · exact hc false
    · simpa only [fE,cF] using
        hw (.inl (nm hn (finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2))
    · exact hc false
    · rcases v with p|(p|(p|(p|p)))
      · exact hc false
      · exact hc true
      · exact hc false
      · exact hc false
      · exact hc false
    · exact hc false
  · rcases w with i|(i|i)
    · refine Zao (fun j=> ?_) (fun j=> ?_) i
      · convert (hp_mono
          (hp_wire (fun _:Unit=> (.inl (finProdFinEquiv.symm j):HookContent.SlotFrameInput n r)))
          (show 0 ≤ HookContent.tableauWeylDataCost n r+3 by omega)) using 1
        funext x u
        simp only [fE,cF,ZaS,Zbe]
      · simpa only [fE,cF,ZaT] using hc false
    · simpa only [fE,cF] using
        hw (.inr (nm hn i.1,finProdFinEquiv.symm i.2))
    · exact hc false
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
end
section
end
section
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
end
section
open Matrix
end
section
open Matrix
open BooleanPrograms GTAlternating.Bases
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open BooleanPrograms GTAlternating.Bases
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms GTAlternating.Bases
end
section
open BooleanPrograms GTAlternating.Bases
end
section
end
section
end
section
open Matrix
open BooleanPrograms
lemma LH (n r:ℕ) (hn:0 < n):
    ∃ C:Circuit (aH n r) (aH n r),
      circuitSize C ≤ mh n r ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (j1 n r hn):Op (Bits (aH n r))):=
  clean_blockXorFiniteCircuit (K:=PEmpty) _ (Km hn)
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
attribute [local instance] Classical.propDecidable
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
end
section
open Matrix
open GTAlternating.Bases
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
end
section
end
section
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma YI {n q:ℕ} (hn:0 < n) (hq:0 < q):
    aj (@m4 n q) (n*n*(n*(2*(q+q)+11)+3)):=by
  have H:=wF (fun (x:Bits (n*(q+q))) (c:HookGrid n)=> m4 x c)
    (fun c=> hp_tableauPrefixGridBit hn hq n (c.1.val,c.2.val))
  simpa only [HookGrid,ZaL,Zan] using H
lemma Wj (n k:ℕ) (hn:0 < n):
    aj (fun x:HookGrid n → Bool=> fun _:Unit=> m5 n k x) 3:=by
  by_cases hk:k < n
  · convert (hp_mono
      (hp_wire (fun _:Unit=> (⟨k,hk⟩,⟨0,(ZaE k).trans_lt hk⟩):Unit → HookGrid n))
      (by decide:0 ≤ 3)) using 1
    funext x u
    simp only [m5,dif_pos hk,Zbe]
  · simpa only [m5,dif_neg hk] using hp_const ((⟨0,hn⟩,⟨0,hn⟩):HookGrid n) false
lemma U6 (n k:ℕ) (hn:0 < n):
    aj (fun x:HookGrid n → Bool=> fun _:Unit=> n8 n k x) 4:=by
  exact hp_neg (Wj n k hn)
end
section
namespace HookContent
open BooleanPrograms
lemma Tg {B q:ℕ} (hB:0 < B) (hq:0 < q):
    aj (@rN B q) (slotTableauGridCost B q):=by
  let i₀:c9 B q:=.inl (⟨0,hB⟩,⟨0,hB⟩)
  have H:=hp_comp (Z6 i₀ hq)
    (WU (B:=B) (q:=q) (.inl (⟨0,hB⟩,⟨0,hB⟩)))
  exact H
end HookContent
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma W2 (n:ℕ) (hn:0 < n):
    aj (tB n) (n*n*(n*(2*((qubits n+1)+(qubits n+1))+11)+3)):=by
  have H:=hp_map (YI (q:=qubits n+1) hn (by omega))
    ((finProdFinEquiv:Fin n×Fin n ≃ _).symm)
  exact H
lemma W1 (n k:ℕ) (hn:0 < n):aj (tA n k) 4:=by
  have H:=hp_map (hp_comp (hp_wire (fun c:HookGrid n=> finProdFinEquiv c))
    (U6 n k hn)) (fun _:Fin 1=> ())
  exact H
lemma U8 (n r:ℕ) (hn:0 < n) (hr:0 < r):
    aj (sS n r) (HookContent.slotTableauGridCost n r):=by
  have H:=hp_map (hp_comp (hp_wire (Zaf (HookContent.SlotFrameInput n r)))
    (HookContent.Tg hn hr))
    (fun j:Fin ((n*n)*r)=>
      ((finProdFinEquiv:Fin n×Fin n ≃ _).symm (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2))
  convert H using 1 <;> first | rfl | simp only [ZbC]
lemma Uo (n r:ℕ):aj (kv n r) (n*r*7):=by
  have H (j:Fin (n*r)):=wH
    (hp_wire (fun _:Unit=> (0:Fin (1+n*r)))) (hp_const (0:Fin (1+n*r)) false)
    (hp_wire (fun _:Unit=> j.natAdd 1))
  have HA:=wF (fun (x:Bits (1+n*r)) (j:Fin (n*r))=> kv n r x j) H
  simpa only [Zan] using HA
end
section
open Matrix
lemma Vu (n r:ℕ) (hn:0 < n):
    ∃ C:Circuit (ai n r) (ai n r),
      circuitSize C ≤ kx n r (sv n) ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (l5 n r):Op (Bits (ai n r))):=
  clean_finiteComputedXorCircuit (W:=eI n r) pW v3
    (tB n) (dataShape_disjoint n r) (W2 n hn)
lemma Vt (n k r:ℕ) (hn:0 < n):
    ∃ C:Circuit (ai n r) (ai n r),
      circuitSize C ≤ kx n r 4 ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (l4 n k r):Op (Bits (ai n r))):=
  clean_finiteComputedXorCircuit (W:=eI n r) wc vZ
    (tA n k) (dataValid_disjoint n r) (W1 n k hn)
lemma TG (n r:ℕ) (hn:0 < n) (hr:0 < r):
    ∃ C:Circuit (ai n r) (ai n r),
      circuitSize C ≤ kx n r (HookContent.slotTableauGridCost n r) ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (kQ n r):Op (Bits (ai n r))):=
  clean_finiteComputedXorCircuit (W:=eI n r) t7 vI
    (sS n r) (dataTableau_disjoint n r) (U8 n r hn hr)
lemma Sf (n r:ℕ):
    ∃ C:Circuit (ai n r) (ai n r),
      circuitSize C ≤ kx n r (n*r*7) ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (eV n r):Op (Bits (ai n r))):=
  clean_finiteComputedXorCircuit (W:=eI n r) iT vu
    (kv n r) (dataHighWord_disjoint n r) (Uo n r)
end
section
open Matrix
lemma Jm (n r:ℕ) (hn:0 < n) (accuracy:ℕ):
    ∃ (V:Zab (Bits (bo n r)) ℂ)
      (C:Circuit (bo n r) (bo n r)),
      circuitSize C ≤ jr n r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bo n r))) ∧
      ∀ x y,‖(V:Op (Bits (bo n r))) x y-
        (i7 n r hn:Op (Bits (bo n r))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  let w:=bo n r
  let p:=accuracy+(w+2)*2
  let s:=(w+nR n (qubits n+1))+
    (w+pv n n (aC n) r+k6 n n p)
  obtain ⟨D,hsD,hoD,hcD⟩:=QL n (qubits n+1) hn (by omega)
  have hF:∃ (V:Zab (Bits w) ℂ) (C:Circuit w w),circuitSize C ≤ s ∧
      (∀ i,(C.output i).val=i.val) ∧ circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits w)) ∧
      ∀ x y,‖(V:Op (Bits w)) x y-(nU n r:Op (Bits w)) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    refine ⟨nU n r,cS D (g4 n r),?_,fun _=> rfl,
      selectedCircuit_clean D _ _ hcD,?_⟩
    · rw [wQ]
      dsimp [s,w]
      omega
    · intro x y;rw [sub_self,norm_zero];positivity
  have hGT:=exists_cleanLiftApproximation (jq n r)
    (c6 (i5 n n r) (gd n n hn))
    (((2:ℝ)^p)⁻¹) (by positivity)
    (exists_cleanLiftApproximation (i5 n n r) (gd n n hn)
      (((2:ℝ)^p)⁻¹) (by positivity) (Pz n n hn p))
  have hG:∃ (V:Zab (Bits w) ℂ) (C:Circuit w w),circuitSize C ≤ s ∧
      (∀ i,(C.output i).val=i.val) ∧ circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits w)) ∧
      ∀ x y,‖(V:Op (Bits w)) x y-(sj n r hn:Op (Bits w)) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    obtain ⟨V,C,hs,ho,hc,he⟩:=hGT
    refine ⟨V,C,hs.trans ?_,ho,hc,he⟩
    dsimp [s,w]
    omega
  obtain ⟨V,C,hs,ho,hc,he⟩:=an
    [nU n r,sj n r hn] s (((2:ℝ)^p)⁻¹) (by positivity) (by
      intro U hU
      simp only [Zca,Zcj,or_false] at hU
      rcases hU with rfl|rfl
      · exact hF
      · exact hG)
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [jr,w,p,s,ZaD,Zbp] using hs
  · intro x y
    have H:=he x y
    simp only [Zcc,ZbN,mul_one,ZaD,Zbp] at H
    exact H.trans (by simpa only [w,p] using unitaryProduct_precision_factor w 2 accuracy)
end
section
open Matrix
open BooleanPrograms
lemma QK (n r q:ℕ) (hn:0 < n) (hr:0 < r) (hq:0 < q):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ dI n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (qw n r q):Op (Bits (aD n r q))):=by
  obtain ⟨C,hs,ho,hc⟩:=clean_finiteComputedXorCircuit (@vJ n r q) v7 vj cosetSort_disjoint (Y2 hn hr)
  refine ⟨C,hs.trans ?_,ho,hc⟩
  unfold dI
  apply Zcu
  apply ZbD
  apply ZbD
  omega
lemma MS (n r q:ℕ) (hn:0 < n) (hr:0 < r) (hq:0 < q):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ dI n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (pk n r q):Op (Bits (aD n r q))):=by
  obtain ⟨C,hs,ho,hc⟩:=clean_finiteComputedXorCircuit (@tD n r q) v5 iW cosetProduct_disjoint (DM hn hq)
  refine ⟨C,hs.trans ?_,ho,hc⟩
  unfold dI
  apply Zcu
  apply ZbD
  apply ZbD
  omega
lemma Om (n r q:ℕ) (hn:0 < n) (hr:0 < r) (hq:0 < q):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ dI n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (m0 n r q):Op (Bits (aD n r q))):=by
  obtain ⟨C,hs,ho,hc⟩:=clean_finiteComputedXorCircuit (@t_ n r q) vS i9 cosetDivide_disjoint (MB hn hq)
  refine ⟨C,hs.trans ?_,ho,hc⟩
  unfold dI
  apply Zcu
  apply ZbD
  apply ZbD
  omega
lemma Kx (n r q:ℕ) (hn:0 < n) (hr:0 < r) (hq:0 < q):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ dI n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (lQ n r q):Op (Bits (aD n r q))):=by
  obtain ⟨C,hs,ho,hc⟩:=clean_finiteComputedXorCircuit (@r2 n r q) u4 jz cosetCanonical_disjoint (N0 hn hr hq)
  refine ⟨C,hs.trans ?_,ho,hc⟩
  unfold dI
  apply Zcu
  apply ZbD
  apply ZbD
  omega
lemma R_ (n r q:ℕ) (hn:0 < n) (hr:0 < r) (hq:0 < q):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ dI n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (oh n r q):Op (Bits (aD n r q))):=by
  obtain ⟨C,hs,ho,hc⟩:=clean_finiteComputedXorCircuit (@r2 n r q) wd la cosetRaw_disjoint (F8 hn hr hq)
  refine ⟨C,hs.trans ?_,ho,hc⟩
  unfold dI
  apply Zcu
  apply ZbD
  apply ZbD
  omega
end
section
open Matrix
lemma JL (n r q:ℕ):
    (kd n r q).prod=ah (iL n r q):=by
  apply ZaC
  simp only [kd,Zcc,ZbN,mul_one,
    ZbA,kT,iL]
lemma MU (n r q:ℕ) (hn:0 < n) (hr:0 < r) (hq:0 < q):
    ∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ aD n r q+5*dI n r q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (iL n r q):Op (Bits (aD n r q))):=by
  have H:∀ U ∈ kd n r q,∃ C:Circuit (aD n r q) (aD n r q),
      circuitSize C ≤ dI n r q ∧ (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(U:Op (Bits (aD n r q))):=by
    intro U hU
    simp only [kd,Zca,Zcj,or_false] at hU
    rcases hU with rfl|rfl|rfl|rfl|rfl
    · exact R_ n r q hn hr hq
    · exact Kx n r q hn hr hq
    · obtain ⟨C,hs,ho,hc⟩:=QJ n r q
      refine ⟨C,hs.trans ?_,ho,hc⟩
      unfold dI
      omega
    · exact Om n r q hn hr hq
    · exact MS n r q hn hr hq
  obtain ⟨C,hs,ho,hc⟩:=yc (kd n r q) (dI n r q) H
  refine ⟨C,?_,ho,?_⟩
  · simpa only [kd,ZaD,Zbp] using hs
  · simpa only [JL] using hc
end
section
open Matrix
lemma PA (N r:ℕ) (hN:0 < N) (hr:0 < r) (j:Fin N) (accuracy:ℕ):
    ∃ (V:Zab (Bits (a0 N r (qubits N+1))) ℂ)
      (C:Circuit (a0 N r (qubits N+1)) (a0 N r (qubits N+1))),
      circuitSize C ≤ iV N r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a0 N r (qubits N+1)))) ∧
      ∀ x y,‖(V:Op (Bits (a0 N r (qubits N+1)))) x y-
        (lj N r hN j:Op (Bits (a0 N r (qubits N+1)))) x y‖ ≤
          ((2:ℝ)^accuracy)⁻¹:=by
  have H:=exists_cleanLiftApproximation (eT r (qubits N+1) j)
    (nr N r hN j) (((2:ℝ)^accuracy)⁻¹) (by positivity)
    (Oq N r hN hr j accuracy)
  obtain ⟨V,C,hs,ho,hc,he⟩:=H
  refine ⟨V,C,hs.trans ?_,ho,hc,he⟩
  unfold iV
  omega
lemma Sb {N:ℕ} (r q:ℕ) (j:Fin N) (hq:0 < q):
    ∃ C:Circuit (a0 N r q) (a0 N r q),
      circuitSize C ≤ a0 N r q+np N q ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(kY r q j:Op (Bits (a0 N r q))):=by
  obtain ⟨C,hs,ho,hc⟩:=Im q j hq
  refine ⟨cS C (s_ N r q),?_,fun _=> rfl,?_⟩
  · rw [wQ]
    omega
  · exact selectedCircuit_clean C (s_ N r q) _ hc
lemma EK (N r:ℕ) (hN:0 < N) (hr:0 < r)
    (m:ℕ) (hm:m ≤ N) (accuracy:ℕ):
    ∀ U ∈ gj N r hN m hm,
      ∃ (V:Zab (Bits (a0 N r (qubits N+1))) ℂ)
        (C:Circuit (a0 N r (qubits N+1)) (a0 N r (qubits N+1))),
        circuitSize C ≤ iV N r accuracy ∧
        (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a0 N r (qubits N+1)))) ∧
        ∀ x y,‖(V:Op (Bits (a0 N r (qubits N+1)))) x y-
          (U:Op (Bits (a0 N r (qubits N+1)))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  intro U hU
  simp only [gj,List.mem_flatten,List.mem_reverse,List.mem_ofFn] at hU
  obtain ⟨l,⟨j,rfl⟩,hU⟩:=hU
  simp only [Zca,Zcj,or_false] at hU
  rcases hU with rfl|rfl
  · obtain ⟨C,hs,ho,hc⟩:=Sb r (qubits N+1) (Zaz hm j) (by omega)
    refine ⟨kY r (qubits N+1) (Zaz hm j),C,hs.trans ?_,ho,hc,?_⟩
    · unfold iV
      omega
    · intro x y
      simp only [sub_self,norm_zero]
      positivity
  · exact PA N r hN hr (Zaz hm j) accuracy
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma MW (N r:ℕ) (hN:0 < N) (hr:0 < r)
    (m:ℕ) (hm:m ≤ N) (accuracy:ℕ):
    ∃ (V:Zab (Bits (a0 N r (qubits N+1))) ℂ)
      (C:Circuit (a0 N r (qubits N+1)) (a0 N r (qubits N+1))),
      circuitSize C ≤ mE N r m accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (a0 N r (qubits N+1)))) ∧
      ∀ x y,‖(V:Op (Bits (a0 N r (qubits N+1)))) x y-
        (fp N r hN m hm:Op (Bits (a0 N r (qubits N+1)))) x y‖ ≤
          ((2:ℝ)^accuracy)⁻¹:=by
  let acc:=accuracy+(a0 N r (qubits N+1)+2)*(2*m)
  have H:=EK N r hN hr m hm acc
  obtain ⟨V,C,hs,ho,hc,he⟩:=an
    (gj N r hN m hm) (iV N r acc) (((2:ℝ)^acc)⁻¹) (by positivity) H
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [AO,mE,acc] using hs
  · intro x y
    rw [← J0 N r hN m hm]
    exact (he x y).trans (by simpa only [AO,acc] using
      unitaryProduct_precision_factor (a0 N r (qubits N+1)) (2*m) accuracy)
end
section
open Matrix
lemma Sw (n r:ℕ) (hn:0 < n):
    (mT n r hn).prod=lv n r hn:=by
  simp only [mT,Zcc,ZbN,mul_one,lv,mul_assoc]
lemma LY (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∀ U ∈ mT n r hn,
      ∃ (V:Zab (Bits (aD n r (qubits n+1))) ℂ)
        (C:Circuit (aD n r (qubits n+1)) (aD n r (qubits n+1))),
        circuitSize C ≤ jl n r accuracy ∧
        (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aD n r (qubits n+1)))) ∧
        ∀ x y,‖(V:Op (Bits (aD n r (qubits n+1)))) x y-
          (U:Op (Bits (aD n r (qubits n+1)))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  intro U hU
  simp only [mT,Zca,Zcj,or_false] at hU
  rcases hU with rfl|rfl|rfl
  · obtain ⟨C,hs,ho,hc⟩:=MU n r (qubits n+1) hn hr (by omega)
    refine ⟨_,C,hs.trans ?_,ho,hc,?_⟩
    · unfold jl;omega
    · intro x y;simp only [sub_self,norm_zero];positivity
  · obtain ⟨V,C,hs,ho,hc,he⟩:=exists_cleanLiftApproximation
      (d2 n r (qubits n+1)) (fp n r hn n le_rfl)
      (((2:ℝ)^accuracy)⁻¹) (by positivity) (MW n r hn hr n le_rfl accuracy)
    exact ⟨V,C,hs.trans (by unfold jl;omega),ho,hc,he⟩
  · obtain ⟨C,hs,ho,hc⟩:=QK n r (qubits n+1) hn hr (by omega)
    refine ⟨_,C,hs.trans ?_,ho,hc,?_⟩
    · unfold jl;omega
    · intro x y;simp only [sub_self,norm_zero];positivity
lemma Vs (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (aD n r (qubits n+1))) ℂ)
      (C:Circuit (aD n r (qubits n+1)) (aD n r (qubits n+1))),
      circuitSize C ≤ ny n r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aD n r (qubits n+1)))) ∧
      ∀ x y,‖(V:Op (Bits (aD n r (qubits n+1)))) x y-
        (lv n r hn:Op (Bits (aD n r (qubits n+1)))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  let acc:=accuracy+(aD n r (qubits n+1)+2)*3
  obtain ⟨V,C,hs,ho,hc,he⟩:=an (mT n r hn)
    (jl n r acc) (((2:ℝ)^acc)⁻¹) (by positivity)
    (LY n r hn hr acc)
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [ny,mT,ZaD,Zbp,acc] using hs
  · intro x y
    rw [← Sw n r hn]
    exact (he x y).trans (by simpa only [mT,ZaD,Zbp,acc] using
      unitaryProduct_precision_factor (aD n r (qubits n+1)) 3 accuracy)
end
section
open Matrix
lemma C9 (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (aD n r (qubits n+1))) ℂ)
      (C:Circuit (aD n r (qubits n+1)) (aD n r (qubits n+1))),
      circuitSize C ≤ ib n r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aD n r (qubits n+1)))) ∧
      ∀ x y,‖(V:Op (Bits (aD n r (qubits n+1)))) x y-
        (cY n r hn:Op (Bits (aD n r (qubits n+1)))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  let w:=aD n r (qubits n+1)
  let p:=accuracy+(w+2)*2
  let s:=ny n r p+(w+lk n (2*n) p)
  have hP:=Vs n r hn hr p
  have hF:=MT n r hn p
  have abF:∀ U ∈ [kc n r hn,lv n r hn],
      ∃ (V:Zab (Bits w) ℂ) (C:Circuit w w),circuitSize C ≤ s ∧
        (∀ i,(C.output i).val=i.val) ∧ circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits w)) ∧
        ∀ x y,‖(V:Op (Bits w)) x y-(U:Op (Bits w)) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    intro U hU
    simp only [Zca,Zcj,or_false] at hU
    rcases hU with rfl|rfl
    · obtain ⟨V,C,hs,ho,hc,he⟩:=hF
      exact ⟨V,C,hs.trans (by dsimp [s,w];omega),ho,hc,he⟩
    · obtain ⟨V,C,hs,ho,hc,he⟩:=hP
      exact ⟨V,C,hs.trans (by dsimp [s];omega),ho,hc,he⟩
  obtain ⟨V,C,hs,ho,hc,he⟩:=an
    [kc n r hn,lv n r hn] s (((2:ℝ)^p)⁻¹) (by positivity) abF
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [ib,w,p,s,ZaD,Zbp] using hs
  · intro x y
    have H:=he x y
    simp only [Zcc,ZbN,mul_one,ZaD,Zbp] at H
    exact H.trans (by simpa only [w,p] using unitaryProduct_precision_factor w 2 accuracy)
lemma G5 (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (aD n r (qubits n+1))) ℂ)
      (C:Circuit (aD n r (qubits n+1)) (aD n r (qubits n+1))),
      circuitSize C ≤ ib n r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aD n r (qubits n+1)))) ∧
      ∀ x y,‖(V:Op (Bits (aD n r (qubits n+1)))) x y-
        (cY n r hn:Op (Bits (aD n r (qubits n+1))))ᴴ x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=
  exists_cleanAdjointApproximation _ _ (C9 n r hn hr accuracy)
end
section
open Matrix
lemma FX (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (bo n r)) ℂ)
      (C:Circuit (bo n r) (bo n r)),
      circuitSize C ≤ gr n r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bo n r))) ∧
      ∀ x y,‖(V:Op (Bits (bo n r))) x y-
        (fm n r hn:Op (Bits (bo n r))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  let w:=bo n r
  let p:=accuracy+(w+2)*2
  let s:=(w+ib n r p)+jr n r p
  let U:=c6 (c0 n r) (star (cY n r hn))
  have hI:=exists_cleanLiftApproximation (c0 n r)
    (star (cY n r hn)) (((2:ℝ)^p)⁻¹) (by positivity)
    (G5 n r hn hr p)
  have hF:=Jm n r hn p
  have abF:∀ A ∈ [U,i7 n r hn],
      ∃ (V:Zab (Bits w) ℂ) (C:Circuit w w),circuitSize C ≤ s ∧
        (∀ i,(C.output i).val=i.val) ∧ circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits w)) ∧
        ∀ x y,‖(V:Op (Bits w)) x y-(A:Op (Bits w)) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    intro A hA
    simp only [Zca,Zcj,or_false] at hA
    rcases hA with rfl|rfl
    · obtain ⟨V,C,hs,ho,hc,he⟩:=hI
      exact ⟨V,C,hs.trans (by dsimp [s,w];omega),ho,hc,he⟩
    · obtain ⟨V,C,hs,ho,hc,he⟩:=hF
      exact ⟨V,C,hs.trans (by dsimp [s];omega),ho,hc,he⟩
  obtain ⟨V,C,hs,ho,hc,he⟩:=an
    [U,i7 n r hn] s (((2:ℝ)^p)⁻¹) (by positivity) abF
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [gr,w,p,s,ZaD,Zbp] using hs
  · intro x y
    have H:=he x y
    simp only [Zcc,ZbN,mul_one,ZaD,Zbp] at H
    exact H.trans (by simpa only [w,p] using unitaryProduct_precision_factor w 2 accuracy)
end
section
variable {I:Type} {F N r m accuracy:I → ℕ}
end
section
open BooleanPrograms
variable {I:Type} {F n r q:I → ℕ}
end
section
set_option maxHeartbeats 800000
variable {I:Type} {F N B c a:I → ℕ}
end
section
end
section
variable {I:Type} {F n r accuracy:I → ℕ}
end
section
end
section
end
section
end
section
open Matrix
lemma FW (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (aH n r)) ℂ)
      (C:Circuit (aH n r) (aH n r)),
      circuitSize C ≤ eg n r accuracy ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aH n r))) ∧
      ∀ x y,‖(V:Op (Bits (aH n r))) x y-
        (fl n r hn:Op (Bits (aH n r))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  let w:=aH n r
  let p:=accuracy+(w+2)*2
  let s:=(w+gr n r p)+mh n r
  let L:=c6 (eQ (HookContent.SlotFrameInput n r) (cU n r) PEmpty)
    (fm n r hn)
  let I:=ah (j1 n r hn)
  have hL:=exists_cleanLiftApproximation
    (eQ (HookContent.SlotFrameInput n r) (cU n r) PEmpty)
    (fm n r hn) (((2:ℝ)^p)⁻¹) (by positivity)
    (FX n r hn hr p)
  obtain ⟨D,hsD,hoD,hcD⟩:=LH n r hn
  have abF:∀ A ∈ [L,I],∃ (V:Zab (Bits w) ℂ) (C:Circuit w w),
      circuitSize C ≤ s ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits w)) ∧
      ∀ x y,‖(V:Op (Bits w)) x y-(A:Op (Bits w)) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    intro A hA
    simp only [Zca,Zcj,or_false] at hA
    rcases hA with rfl|rfl
    · obtain ⟨V,C,hs,ho,hc,he⟩:=hL
      have hs':circuitSize C ≤ w+gr n r p:=hs
      exact ⟨V,C,hs'.trans (ZdM _ _),ho,hc,he⟩
    · refine ⟨I,D,hsD.trans (by dsimp [s];omega),hoD,hcD,?_⟩
      intro x y;rw [sub_self,norm_zero];positivity
  obtain ⟨V,C,hs,ho,hc,he⟩:=an [L,I] s (((2:ℝ)^p)⁻¹) (by positivity) abF
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [eg,w,p,s,ZaD,Zbp] using hs
  · intro x y
    have H:=he x y
    simp only [Zcc,ZbN,mul_one,ZaD,Zbp] at H
    exact H.trans (by simpa only [w,p] using unitaryProduct_precision_factor w 2 accuracy)
lemma Jr (n r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (1+aH n r)) ℂ)
      (C:Circuit (1+aH n r) (1+aH n r)),
      circuitSize C ≤ (eg n r accuracy+1)*(eg n r accuracy+80002) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (1+aH n r))) ∧
      ∀ x y,‖(V:Op (Bits (1+aH n r))) x y-
        (aO (fl n r hn):Op (Bits (1+aH n r))) x y‖ ≤
          ((2:ℝ)^accuracy)⁻¹:=by
  apply Ip _ _ (by positivity)
  obtain ⟨V,C,hs,ho,hc,he⟩:=FW n r hn hr accuracy
  exact ⟨V,C,hs,hc,he⟩
end
section
open Matrix
lemma Dj (n k r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∀ U ∈ k_ n k r hn,
      ∃ (V:Zab (Bits (ai n r)) ℂ)
        (C:Circuit (ai n r) (ai n r)),
        circuitSize C ≤ ew n r accuracy ∧ (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ai n r))) ∧
        ∀ x y,‖(V:Op (Bits (ai n r))) x y-
          (U:Op (Bits (ai n r))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  intro U hU
  have Zx (V:Zab (Bits (ai n r)) ℂ)
      (C:Circuit (ai n r) (ai n r))
      (hs:circuitSize C ≤ ew n r accuracy) (ho:∀ i,(C.output i).val=i.val)
      (hc:circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ai n r)))):
      ∃ (W:Zab (Bits (ai n r)) ℂ)
        (D:Circuit (ai n r) (ai n r)),
        circuitSize D ≤ ew n r accuracy ∧ (∀ i,(D.output i).val=i.val) ∧
        circuitUnitary D*inputEmbedding D=inputEmbedding D*(W:Op (Bits (ai n r))) ∧
        ∀ x y,‖(W:Op (Bits (ai n r))) x y-
          (V:Op (Bits (ai n r))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
    refine ⟨V,C,hs,ho,hc,?_⟩
    intro x y;rw [sub_self,norm_zero];positivity
  simp only [k_,Zca,Zcj,or_false] at hU
  rcases hU with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨C,hs,ho,hc⟩:=Sf n r
    exact Zx _ C (hs.trans (by unfold ew;omega)) ho hc
  · obtain ⟨V,C,hs,ho,hc,he⟩:=exists_cleanLiftApproximation (eF n r)
      (aO (fl n r hn)) (((2:ℝ)^accuracy)⁻¹) (by positivity)
      (Jr n r hn hr accuracy)
    have hs':circuitSize C ≤ ai n r+
        (eg n r accuracy+1)*(eg n r accuracy+80002):=hs
    exact ⟨V,C,hs'.trans (by unfold ew;omega),ho,hc,he⟩
  · obtain ⟨C,hs,ho,hc⟩:=TG n r hn hr
    exact Zx _ C (hs.trans (by unfold ew;omega)) ho hc
  · obtain ⟨C,hs,ho,hc⟩:=Vt n k r hn
    exact Zx _ C (hs.trans (by unfold ew;omega)) ho hc
  · obtain ⟨C,hs,ho,hc⟩:=Vu n r hn
    exact Zx _ C (hs.trans (by unfold ew;omega)) ho hc
lemma Kz (n k r:ℕ) (hn:0 < n) (hr:0 < r) (accuracy:ℕ):
    ∃ (V:Zab (Bits (ai n r)) ℂ)
      (C:Circuit (ai n r) (ai n r)),
      circuitSize C ≤ jN n r accuracy ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (ai n r))) ∧
      ∀ x y,‖(V:Op (Bits (ai n r))) x y-
        (bf n k r hn:Op (Bits (ai n r))) x y‖ ≤ ((2:ℝ)^accuracy)⁻¹:=by
  let p:=accuracy+(ai n r+2)*5
  obtain ⟨V,C,hs,ho,hc,he⟩:=an (k_ n k r hn)
    (ew n r p) (((2:ℝ)^p)⁻¹) (by positivity)
    (Dj n k r hn hr p)
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [jN,k_,p,ZaD,Zbp] using hs
  · intro x y
    exact (he x y).trans (by simpa only [k_,p,ZaD,Zbp] using
      unitaryProduct_precision_factor (ai n r) 5 accuracy)
end
section
open Matrix
open scoped ComplexConjugate
end
section
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
end
section
open Matrix
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
open Matrix
open scoped ENNReal
open BooleanPrograms
lemma N2 {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k) (accuracy:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ r):
    aj (dD n k r accuracy) (h7 n r accuracy):=by
  have H:=WY (implementationSeedIndex hn hk accuracy) (h8 hk)
    (nG n accuracy) r yJ (fun i=> i)
  convert H using 1 <;> first | rfl | simp only [h7,implementationChoice_card]
end
section
open Matrix
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Qt {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k) (accuracy:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ r):
    aj (t8 n k r accuracy) (h7 n r accuracy):=
  hp_map (N2 hn hk accuracy yJ) _
lemma Oo {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k) (accuracy:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ r):
    ∃ C:Circuit (aw n k r accuracy) (aw n k r accuracy),
      circuitSize C ≤ 27*aw n k r accuracy+
        62*(aw n k r accuracy*(h7 n r accuracy+4)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (pX n k r accuracy):Op (Bits (aw n k r accuracy))):=
  clean_computedXorWireCircuit _ _ _ _ (Qt hn hk accuracy yJ)
end
section
open Matrix
lemma Cj {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hr:0 < r) (a precision:ℕ) (yJ:∀ i,ch (b5 n k i) ≤ r):
    ∀ U ∈ kF n k r a hn,
      ∃ (V:Zab (Bits (aw n k r a)) ℂ)
        (C:Circuit (aw n k r a) (aw n k r a)),
        circuitSize C ≤ d1 n k r a precision ∧
        (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aw n k r a))) ∧
        ∀ x y,‖(V:Op (Bits (aw n k r a))) x y-
          (U:Op (Bits (aw n k r a))) x y‖ ≤ ((2:ℝ)^precision)⁻¹:=by
  intro U hU
  have Zx (V:Zab (Bits (aw n k r a)) ℂ)
      (C:Circuit (aw n k r a) (aw n k r a))
      (hs:circuitSize C ≤ d1 n k r a precision)
      (ho:∀ i,(C.output i).val=i.val)
      (hc:circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aw n k r a)))):
      ∃ (W:Zab (Bits (aw n k r a)) ℂ)
        (D:Circuit (aw n k r a) (aw n k r a)),
        circuitSize D ≤ d1 n k r a precision ∧
        (∀ i,(D.output i).val=i.val) ∧
        circuitUnitary D*inputEmbedding D=inputEmbedding D*(W:Op (Bits (aw n k r a))) ∧
        ∀ x y,‖(W:Op (Bits (aw n k r a))) x y-
          (V:Op (Bits (aw n k r a))) x y‖ ≤ ((2:ℝ)^precision)⁻¹:=by
    refine ⟨V,C,hs,ho,hc,?_⟩
    intro x y;rw [sub_self,norm_zero];positivity
  simp only [kF,Zca,Zcj,or_false] at hU
  rcases hU with rfl|rfl|rfl
  · obtain ⟨V,C,hs,ho,hc,he⟩:=exists_cleanLiftApproximation
      (prefixEmbedding (ai n r) (aF n k a))
      (bf n k r hn) (((2:ℝ)^precision)⁻¹) (by positivity)
      (Kz n k r hn hr precision)
    have hs':circuitSize C ≤ aw n k r a+jN n r precision:=hs
    exact ⟨V,C,hs'.trans (by unfold d1;omega),ho,hc,he⟩
  · obtain ⟨C,hs,ho,hc⟩:=Oo hn hk a yJ
    exact Zx _ C (hs.trans (by unfold d1;omega)) ho hc
  · obtain ⟨H,hs,ho,hc⟩:=QB (aF n k a)
    let e:=fZ (ai n r) (aF n k a)
    let C:=cS H e
    have yu:circuitSize C ≤ aw n k r a+5*(aF n k a+1)^2:=by
      rw [wQ]
      exact Zcu hs _
    exact Zx _ C (yu.trans (by unfold d1;omega)) (fun _=> rfl)
      (selectedCircuit_clean H e _ hc)
lemma Il {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k) (hr:0 < r)
    (a precision:ℕ) (yJ:∀ i,ch (b5 n k i) ≤ r):
    ∃ (V:Zab (Bits (aw n k r a)) ℂ)
      (C:Circuit (aw n k r a) (aw n k r a)),
      circuitSize C ≤ i0 n k r a precision ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (aw n k r a))) ∧
      ∀ x y,‖(V:Op (Bits (aw n k r a))) x y-
        (cC n k r a hn:Op (Bits (aw n k r a))) x y‖ ≤ ((2:ℝ)^precision)⁻¹:=by
  let p:=precision+(aw n k r a+2)*3
  obtain ⟨V,C,hs,ho,hc,he⟩:=an (kF n k r a hn)
    (d1 n k r a p) (((2:ℝ)^p)⁻¹) (by positivity)
    (Cj hn hk hr a p yJ)
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [i0,kF,p,ZaD,Zbp] using hs
  · intro x y
    exact (he x y).trans (by simpa only [kF,p,ZaD,Zbp] using
      unitaryProduct_precision_factor (aw n k r a) 3 precision)
end
section
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
lemma Jq {n k rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hrd:0 < rd) (hrk:0 < rk) (a precision:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ rk):
    ∃ (V:Zab (Bits (bH n k rd rk a)) ℂ)
      (C:Circuit (bH n k rd rk a) (bH n k rd rk a)),
      circuitSize C ≤ lA n k rd rk a precision ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bH n k rd rk a))) ∧
      ∀ x y,‖(V:Op (Bits (bH n k rd rk a))) x y-
        (m_ n k rd rk a hn:Op (Bits (bH n k rd rk a))) x y‖ ≤ ((2:ℝ)^precision)⁻¹:=by
  let e₀:=b2 n rd (qubits n+1)
  let e₁:=fW n k rk a
  let factors:=[c6 (cj e₀ e₁) (cC n k rk a hn),
    c6 (bU e₀ e₁) (cY n rd hn)]
  let p:=precision+(bH n k rd rk a+2)*2
  have hf:∀ U ∈ factors,
      ∃ (V:Zab (Bits (bH n k rd rk a)) ℂ)
        (C:Circuit (bH n k rd rk a) (bH n k rd rk a)),
        circuitSize C ≤ iR n k rd rk a p ∧ (∀ i,(C.output i).val=i.val) ∧
        circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bH n k rd rk a))) ∧
        ∀ x y,‖(V:Op (Bits (bH n k rd rk a))) x y-
          (U:Op (Bits (bH n k rd rk a))) x y‖ ≤ ((2:ℝ)^p)⁻¹:=by
    intro U hU
    simp only [factors,Zca,Zcj,or_false] at hU
    rcases hU with rfl|rfl
    · obtain ⟨V,C,hs,ho,hc,he⟩:=exists_cleanLiftApproximation (cj e₀ e₁)
        (cC n k rk a hn) (((2:ℝ)^p)⁻¹) (by positivity)
        (Il hn hk hrk a p yJ)
      have hs':circuitSize C ≤ bH n k rd rk a+i0 n k rk a p:=hs
      exact ⟨V,C,hs'.trans (by unfold iR;omega),ho,hc,he⟩
    · obtain ⟨V,C,hs,ho,hc,he⟩:=exists_cleanLiftApproximation (bU e₀ e₁)
        (cY n rd hn) (((2:ℝ)^p)⁻¹) (by positivity)
        (C9 n rd hn hrd p)
      have hs':circuitSize C ≤ bH n k rd rk a+ib n rd p:=hs
      exact ⟨V,C,hs'.trans (by unfold iR;omega),ho,hc,he⟩
  obtain ⟨V,C,hs,ho,hc,he⟩:=an factors
    (iR n k rd rk a p) (((2:ℝ)^p)⁻¹) (by positivity) hf
  refine ⟨V,C,?_,ho,hc,?_⟩
  · simpa only [lA,factors,p,ZaD,Zbp] using hs
  · have hprod:factors.prod=m_ n k rd rk a hn:=by
      simp only [factors,Zcc,ZbN,mul_one]
      rfl
    rw [hprod] at he
    intro x y
    exact (he x y).trans (by simpa only [factors,p,ZaD,Zbp] using
      unitaryProduct_precision_factor (bH n k rd rk a) 2 precision)
end
section
end
section
end
section
end
section
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
end RandomDimReduction.Channel
section
open Matrix MeasureTheory RandomDimReduction.Channel
open scoped ComplexConjugate ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq
end
end

set_option autoImplicit false
noncomputable section
open Matrix RandomDimReduction.Channel
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution {n k rd rk : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hrd : 0 < rd) (hrk : 0 < rk) (a precision : ℕ)
    (hwidth : ∀ i,rejectionWidth (implementationChoiceBound n k i) ≤ rk) :
    ∃ (V : Matrix.unitaryGroup (Bits (implementationJointWidth n k rd rk a)) ℂ)
      (C : Circuit (implementationJointWidth n k rd rk a) (implementationJointWidth n k rd rk a)),
      circuitSize C ≤ implementationJointCircuitCost n k rd rk a precision ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V : Op (Bits (implementationJointWidth n k rd rk a))) ∧
      ∀ x y,‖(V : Op (Bits (implementationJointWidth n k rd rk a))) x y-
        (implementationJointUnitary n k rd rk a hn : Op (Bits (implementationJointWidth n k rd rk a))) x y‖ ≤ ((2 : ℝ)^precision)⁻¹ := by
  exact RandomDimReduction.Channel.Jq hn hk hrd hrk a precision hwidth
