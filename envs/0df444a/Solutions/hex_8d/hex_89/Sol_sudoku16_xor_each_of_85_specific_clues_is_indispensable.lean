-- Prove2me | solution 1 for sudoku16_xor_each_of_85_specific_clues_is_indispensable
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:13:38.753607+00:00
-- url     : https://prove2.me/submissions/e55e4ebf-e4ee-4af4-9869-f51ebd70d8d0

import Mathlib.Data.Finset.Card
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace XORClues85
private def clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
private def place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
private def grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
private def readDigit (w i : Nat) := (w >>> (4*i)) % 16
private def data0 : Nat := 0xc8975a4261e3dbf45fd018c37ba269e23ae69bd04cf158717b62f3e859d0ac4efc518d962a4730b89d74062b3fc51ea621ab35f70e8c4d9340bc7ea51d962f870649c15ae2b8f3d9d5c840b1f37ae26ae283df74c069b15b13fae269d854c70c840db91ea62f753da915240fb73e86c5be2f673c840d9a1f673eac8d951b042
private def data1 : Nat := 0xc8d359a126e47bf452f018c37bad6e939ae76bd04cf158217b624fe859d0a3ce4c518d960a273fb81d74052b3fc6e9a62f9c3ab7e4850d1a30b67ef51d924c8c6749d15a82b3f0e9d5a8c04ef37b1262e18bf374c069da5bf30ae269d158c47784cd9612ae0fb53da9152c0fb73e86450e2fb73c684a91dfb63ea48d951c270
private def data5 : Nat := 0x48c159d26ae37bf159d048c37bf26ae26ae37bf048c159d37bf26ae159d048c40c851d962ea73fb51d940c873fb62ea62ea73fb40c851d973fb62ea51d940c88c049d15ae26bf379d158c04bf37ae26ae26bf378c049d15bf37ae269d518c04c840d951ea62fb73d951c840fb73ea62ea62fb73c840d951fb73ea62d915c840
private def data10 : Nat := 0x986754a12ce3dbf152d0f8c37ba46e9cfae39bd0465128747b3216e8f9d05ace4c518d960a273fb81d74052b3fc6e9a629fc3ab7e4850d1a30b67ef51d924c856749c13a82bdf0e9dfc8a04e537b1262e18bdf74c069a35ba305e269d1f8c747849d6c12ae0fb53dc51a490fb73e86230e2fb75c684a91dfb6ae238d951c740
private def data15 : Nat := 0x48c95ad761e32bfd5f9018c32ab46e726ae7fb304c51d8917b3246e8f9d05ac4fc8b2d960ea7351e1d7405823fc6b9a629513ca47b8f0de3a0b67ef51d924c85c74391bae268f0d9d1a8c04f537be268e26adf7bc049135b03f5e269d81ac74c840db91ea6257f3f951c840db73ea62a3e2f675c840d91b7b6dea32195fc840
private def data18 : Nat := 0x68c95ad721e34bf159d048c3fba267e2fae67b304c51d8947b321fe869d05aceac8125960db73f471d5406823fcb9ea62f9b3ca47e850d1340b7def51a962c85c74391bae268f0d9d1f8c04b537ae268e26afd71c049b35b03a5e269d8f4c17c840db91ea62f753d951c840fb73ea62a3e2f675c840d19bfb67ea32d951c840
private def data23 : Nat := 0x92c75da168e34bf45bd018c3f7a26e986ae9fb324c01d5717f3246eb59d0a8cefc852a960d4731b31d740c8e2fb659a625913fbc7a840dea40b67ed5139f2c87c843915ae26bf0d9d158c0f43b7ae262e6abd478c0f9135b03fae269d158c74c840d6917ae25bf3da91c850fb43e76253e2fb74086cd9a1fb76ea32d951c840
private def data25 : Nat := 0x19c7543268edabf25fd018c37ba469e86ae9dbf04c5173247b326ae1f9d058c5fc0b8d962a473e119d84072e3fc6b5a62ea13c5b078f4d9347b6fea51d920c87c84591dae263f0b9d1f8c0b4537ae26ae2634f78c0b9d15b035ae269d1f8c74c849db617ae052f3da51c290fb43e867e302f754c861b9adfb67ea38d952c140
private def data27 : Nat := 0x62975da18ce34bf15fd048c37ba269e8cae39bf0462157d47b3216ef59d0a8cefc812a960d4735b39d74058b2fc6e1a6215f3cb7ea840d9a40b67ed5139f2c870849c15a32bdfe69d5c8f03e617ab242e6abd478c0f9135b13fae269d458c07c840db912ae657f35a91c8f04b73ed62d3e25674cf80b9a1fb76ea32d951c840
private def data28 : Nat := 0x49d653a17ce82bf15bfe98c32a0d67423ae07bd846f15c9c786214fb59d0a3e40c81fd96eba735251d7406823fcbe9a62e953ab7048f1dc3afb7ce251d964087c049d15a8263feb9d158bc4ef37a0268e6a32f74c0b9d15bf32ae069d154c87e84cd6910a725bf3a921c450fb83e76ddb50f873c6e429a1f673ba2ed951c840
private def data33 : Nat := 0xc6395da271e84bf45bde18c30af267929ae07bf84c6153d178f2643b59d0eac54c018f962da73ebe1d8406b73fc529a6297a3c50eb8f1d43afb7de2514960c8c074b91da6253f8e9d158c04ef37ba268e263fa74c0b9d15bf3a5e269d814c077849d251fae0cb63a651c490db73e8f2d302fb7ec864a951fbec6a381952d740
private def data35 : Nat := 0x986754d12ce3abf45bd018c3f7a26e92fae69b304851d7cc7132faeb69d05845ac812d960b473fee1d7406823fc5b9a629fc35b7ea840d1340ba7ef51d962c886743c15a92bef0d9dfc840ae537b1261e2abdf78c069435b0359e264d1f8ca77840dbc19a62fe53dce15890fb43a762a352f674c8e0d91bfb69ea32d751c840
private def data36 : Nat := 0x98c6543721edabf15bd798c3fa026e426ae0fbd84c5173947f321aeb69d058ce4c518d960ba73f271d8406523fcbe9a629ab3cfe74850d13f0ba7e251d964c85c749d1bae238f069d1f8c0a45673b2e8e2634f71c0b9da5ba305e269d8f4c17c849db510ae6f273a351c290fb74e86dd0e2f674c831a95bfb67ea38d952c140
private def data38 : Nat := 0x48c159d26ae37bf159d048c37bf26ae26ae37bf048c159d37bf26ae159d048c40c851d96bea73f251d940c873f26bea62ea73fb40c851d973fb62ea51d940c88c049d15ae26bf379d158c04bf37ae26ae26bf378c049d15bf37ae269d158c04c840d951ea6bf273d951c840f273ea6bea62fb73c840d951fb73ea62d951c840
private def data40 : Nat := 0xc9d75a4261e38bf452f018c37bad6e986ae39bd04cf157217b326fe859d04ac5ac0b8d962e473f171d84052b3fc6e9a62e913cf70a85bd434fb67ea51d920c8c0745d1ba9268f3e9d158c40ef37ba262e86af374c0b9d15bf3a9e261d854c07e84cdb619a70f253a951c208fb43e76dd302f475ce61a98bfb67ea93d852c140
private def data44 : Nat := 0x68c95a4127e3dbf459d018c3fba267e2fae7db3046c158917b32f6e859d04aca4c8b2596ed073f151d740c823fb6e9a62e913fa47c850db30fb67ed51a942c87c04391ba825dfe69d158c0fe637ba248e26a4d7bc0f9135ba3f5e269d418c07c840d6917ae2fb53d95ac840fb13e762e362fb75c084a91dfb71ea32d956c840
private def data48 : Nat := 0x69315a427ce8dbf152d078c3fba46e9cfae69bd0485127347b82f3e169d05ac8ac0b1f96ed2735451d74068b3fc2e9a62e953ca7048fbd134fb7de251a960c87c843b15a926df0e9d1a8c0fe537b4262e6fa4d78c0b9135b0359e264d1fac87e84cd2519a6037fbd951c840fb73ea62ab02f673c8e4591df376ea9bd251c840
private def data54 : Nat := 0x91c75da286e34bf45fd018c3a7b26e926ae9fb304c5187d87b3264e1f9d0a5cefc5b8a960d2731431d84052b7fc6e9a629713cf4ea850dba40b67ed5139f2c87c84391ba526df0e9d5f8c04e3b7a1261e26adf78c049b35b03a5e269d1f4c87c840d26179eab5f35a71c490fb83ed62d3e2fb75c64089a1fb69ea38d251c740
private def data56 : Nat := 0x968154a27ce3dbf152d098c3fba467e3cae7dbf0486125947bf263e159d0a8c54c0b8a96ed273f181d74052b3fc6e9a62e9c3f170a8b5d4a3fb67ed514920c870843c15a92bdfe69d5c8f04e637a12b2e16abd78c0f9435bf3a9e264d158c07c845d26b9ae0f713da9154c0fb73e862eb02f173c86459adf673ea98d251cb40
private def data59 : Nat := 0x98c75d4126e3abf152fe98c30abd674d6ae0fb374c5128947b3216a8f9d05ec84c01df96eba7352e1d7405823fc6b9a6259c3ab0748fed1a3fb67e251d940c87c04db15a9268f3e9d1a8c0fe537b4262e68a437bc0f9d15bf359e264d81ac07584db6c19ae027f3ca915240fb73e86d30e2f87dc61459abfb763a9ed852c140
private def data61 : Nat := 0x62c95d4178e3abf45bd178c3fa026e989ae0fb3246c157d17f326aeb59d048ce0c8b1f962da735431d540c87efb629a629f735a40c8bed1a47b62ed5139f0c87c84391ba625df0e9d5a8c0fe3b741262e16ad478c0f9b35bf305e269d148ca7c8e9db610a4257f35a41c890fb73ed62d302f475c8e6a91bfb67ea32d951c840
private def data62 : Nat := 0xc28956417ae3dbf459de18c3fb026a73fae07bd246c158917b62fa3859d04ec84c01bf96eda735251d340c872fb6e9a62e9735a40c8fbd17afb6de2513940c8c674391ba825df0e9d158c0fe347ba262e8fa4d7bc069135b03a5e269d1f8c74eb4cd6910a8257f3a951c240fb73e86dd302f875c6e4a91bf867ba3ed951c240
private def data66 : Nat := 0xc29754a861e3dbf15bd098c32af467e86ae3dbf047c159247f3216eb59d0a8ce4c812f960da735b39d540c827fb6e1a621753ab4ec8f0d9af0b67ed513924c870849c15a326bfed9d5c8403efb7a1262e6abfd71c049835b13fae269d85c704c840d6917ae25bf3da91c850fb43e26753e2fb74c860d9a1fb76ea32d9518c40
private def data70 : Nat := 0x98c15d4726e3abf152fe98c30ba467dd6ae07b384cf125947b326af159d0e8c84c051f96da273ebe1d74068b3fc259a6259b3ca0e78f1d4a3fb72ed514960c8c0749d15a826bf3e9d158c0bef37a4262e6a3f47dc0b9815bf38ae264915dc075846db912ae0c7f37a91c450fb83ed623b02f87ec6d459a1fced6a3297518b40
private def data72 : Nat := 0xc2d3594761e8abf15b97f8c32a0d6e43fae0db684c51297478621aebf9d053ce4cf18d960ba735279d8405b23fc6e1a6215c3fae748b0d9a30b67e251d9f4c886749c1da52b3f0e9d5c860f4e37a12b2efab4371c069d85b130ae259d8f4c765847d9610ae2cbf3ca915240fb73e86dd0e2fb73c86459a1fb63eac8d9512740
private def data74 : Nat := 0x61975da28ce34bf45fd018c37ba269e2cae39bf04651d8787b32e641f9d05ace1c5a8f962db730439d8402b7efc615a627f13c540a8bed9a40b67ed5139f2c870849c13a526dfeb9d5c8faeb31740261e26bd478c0f9a35bf3a52069de48c71c840d691ea725bf3da91c450fb83e76253e2fb78c640a91dfb67ea32d951c840
private def data77 : Nat := 0x98d753416ce2abf45bfe18c32a0d67926ae09bd748f153cc71326afb59d0e8484c51fd96eba7302e1d7405823fc6b9a62f9a3cb074851de3a0b67e251d9f4c87034cd15a9268feb9d5c8b4aef1730261e6832f74c0b9da5bf2a9e068d354c175840dc619ae2b7f3ac915420fb73e86ddbe2f873c064a951f376ba9ed851c240
private def data79 : Nat := 0x928653417cedabf451d098c3fba267e3cae7dbf04621589b76f21ae859d043c81c5af296ed4730be3d74068b2fc519a62f9135b70a8ced4a40bc7ed513962f870849c15a62b3fed9d5c84fae317b0261eb632d74c0f98a52f3abe069d854c175840db912ae6f7c3ca915840fb73ed62dbe2f673c840a951f673eac2d9518b40
private def data80 : Nat := 0x98c354a126ed7bf251d078c3fba46e93fae69bd047c128547b621fe859d0a3c54cfb8d96ea0731281d740c523fb6e9a62e913af47c850dba30b76e251d9f4c87c649d1ba8253f0e9df58c04e637ab211e28af37bc049d56b03a5e269d1f8c74c840db917ae625f3da91c250fb43e867e652f473c081b9adfb73ea68d952c140
private def data83 : Nat := 0x48c153d26ae97bf159d048c37bf26ae26ae97bf048c153d37bf26ae159d048c40c851d962ea73fb51d940c873fb62ea62ea73fb40c851d973fb62ea51d940c88c04bd15ae263f979d158c04bf37ae26ae263f978c04bd15bf37ae269d158c04c840d951ea62fb73d951c840fb73ea62ea62fb73c840d951fb73ea62d951c840
private def data85 : Nat := 0x689753412cedabf45bde18c3fa026792fae09bd7465183cc71326afb89d0e5454c81fd960ba73e2e1d7405823fc6b9a629fb3ca4e7850d13a0b67e251d9c4f88c745d1ba9263f0e9dfa8c03e547b1261e26a4f70c3b9d85b0359e268d1f4ca77840db619ae2f5c3a951c240fb83e76dd3e2f875c604a91bfb6c3a9ed7518240
private def data86 : Nat := 0x18935a426ced7bf25fd018c37ba469ec6ae79bd048f153247b326fe159d0a8ce4c518d962a073fb79d84052b3fc6e1a621fa3cb7e4850d93a0b67ef51d924c88074cd15a92b3fe69d568f0aec37b1241e2cb4378f069da5bf3a9e264d158c075840dc619ae2fb73ac915240fb73e86dd3e2fb78c064a951fb67ea93d851c240
private def data88 : Nat := 0xc1965da827e34bf45bd098c3f1a267e26ae3fb704c51d8987f3214eb69d05acefc812a960db735413d5406827fcbe9a6297b3c54ea8f0d1a40b7def513962c8c0849713a526dfeb9d5f8c04e3b7a1267e26abfd1c049835b13a5e269d8f4c075840d6917ae2cbf3d971c850fb43ea623ae2f47bc860591dfb6cea32d9518740
private def data94 : Nat := 0xc1d953476ae28bf45b9078c321fa6ed23ae6dbf84c01597876f21aeb59d043ce1c8b2f960da735439d5406827fcbe1a62f7135a4eb8c0d9a40b7ced513962f87e84c915a32bdf069d5c840b1f673a2e162a3fd7ec049b85bf30ae269d854c715846db910ae2f7c3ca915840fb73ed62d0e2f673c84159abfb73eac2d9568140
private def data97 : Nat := 0x61c95a4278e3dbf259d018c3fba46e78fae37bd04c6152947b32f6e159d0a8ce0ca185962db73f451d8402b73fc6e9a62f973ca40e851db347b6def51a920c87c84b913a625df0e9d058cf2be37a4161e26a4d78c0f9b35ba3f5e069d148c72c840db91ea62f753a951c240fb73e86dd3e2f675c840b9a1fb67ea38d951c240
private def data100 : Nat := 0x48c159d26ae37bf159d048c3fb726ae26ae37bf048c159d37bf26ae159d048c40c851d962ea73fb51d940c873fb62ea62ea73fb40c851d973fb62ea51d940c88c049d15ae26bf379d158c04b73fae26ae26bf378c049d15bf37ae269d158c04c840d951ea62fb73d951c840fb73ea62ea62fb73c840d951fb73ea62d951c840
private def data107 : Nat := 0x98c15a4267e3dbf152d078c3fba46e93fae69bd04c5178247b62f3e189d05ace4cf81d962a0735b81d74052b3fc6e9a6259a3cb7e48f0d1a30b76ef51d924c8c6743815a92bdf0e9df8c40ae537b1262e1abdf74c069835b0359e268d1fac747840dc619ae25bf3dc915240fb83ea675ae2fb73c064891dfb63ea98d751c240
private def data110 : Nat := 0x68c953412aed7bf452d018c37bfa69e39ae7dbf046c158217bf26ae859d043c84c012596eda73fb71d940c8b3f26e5a62e5b3fa70c841d9a3fb67ed514920c8d054c91ba8263fe79c1a8405ef37bd262e683fd74c0b9a15bf37ae269d158c045846dc912ae0fb73ca915840fb73e26ded02fb73c68459a1fb73ea62d951c840
private def data111 : Nat := 0x16c759482ae3dbf952de18c3fb0a6748fae0db3746c159247b32f6a159d08ece4c812f960da735b59d740c823fb6e1a6210b3a5e7c8f4d93afb67ed514920c8c674391ba825df0e1d958c0f4e37ba262e8fa4d7bc069135b03a5e269d1f4c877849d6510ae2cbf3ac519840fb73e26dd302fb7ec68459a1fbe6ca32d9518740
private def data114 : Nat := 0x48c159d26ae37bf159d048c37bf26ae26ae37bf048c159d37bf26ae159d048c40c851d962ea73fb51d940c873fb62ea62ea73fb40c851d973fb62ea51d940c88c049d15ae26fb379d158c04bf37ae26ae26bf378c049d15bf37ae269d158c04c840d951ea62bf73d951c840fb73ea62ea62fb73c840d951fb73ea62d951c840
private def data117 : Nat := 0x92c75a4168e3dbf15bd0f8c327a46e986ae39bd04cf175247f3216eb59d0a8c54cfa8d96eb27301e1d8405b73fc629a627913cf40a85edba30b67e251d9c4f8c0845213a96bdf7e9d158c4aef37b0262e6abdf78c049135bf379e062d158ca47840db219ae6f5c3da51c490fb23e8673be2f675c840a91dfc96ea38d7512b40
private def data119 : Nat := 0xc9d75a4261e38bf452f018c37bad6e986ae39bd04cf157217b32f6e859d04ac50cab8d962e473f171d84052b3fc6e9a62e913cfa0785bd434fb67ea51d920c8ca745d139826bf0e9d158c0bef374a262e86a4f71c0b9d35bf309e264da58c17e84cdb917a60f253a951c240fb83e76dd302f675ce41a98bfb67ea38d952c140
private def data121 : Nat := 0x693751428cedabf152def8c30ba4679cfae09bd7465183247b8263a1f9d05ec8ac0bdf962e4735151d74068b3fc2e9a62e913c507a8fbd434fba7e251d960c87c8451dba9263f0e9d1a8c0fe537b4262e6f34a78c0b9d15b0359e264d1fac87e846db519a70c2f3a951c240fb83e76dd302f87ec64159abfb7c6a93de528140
private def data124 : Nat := 0xc8d159426ae37bf15940d8c37bf26ae26ae37bf048c159d37bf26ae159d048c40c851d962ea73fb51d940c873fb62ea62ea73fb40c851d973fb62ea51d940c884059c1dae26bf379d1c8405bf37ae26ae26bf378c049d15bf37ae269d158c04c840d951ea62fb73d951c840fb73ea62ea62fb73c840d951fb73ea62d951c840
private def data128 : Nat := 0x62d759a18ce34bf45bfe18c37a0d692c9ae0db3246f1578178326f4b59d0eac54c018d962ea73fb81d9405b73fc62ea62e7c3af40b851d93afb67e251d9c08470549c1da62b8f3e9d1c8405ef37ba262e6abf378c049d15bf38ae269d154c07e845d9610a72fbc3ac915240fb83e76dd302fb78ce46a951fb763aced9512840
private def data132 : Nat := 0x62d159487ce3abf159fed8c30ba46728cae07b3246f1d5947b326af159d0e8c5ac8b1f962d073e4e1d9406873fb25ca627053ca9e48f1db34fb72ed51ac609870649c1ba825df3e9d1c8405ef37ab262e8a3fd7bc069415bf35ae264d198c07c846d9510ae2b7f3a951c840fb73e26dd302fb7ec68459a1fbe76a32d951c840
private def data134 : Nat := 0x169a53428ced7bf45fd018c37ba269e23ae79bd046f158cc7b82f6e159d0a3484c512d96ea073fbe9d74058b3fc621a620fc3ab71485ed93a1b67ef52d940c87084bc15a9263fed9d5c840aef37b1261e263df78c0b94a5bf3a9e264d158c075840d6c19ae2fb73ac915840fb73ed62d6e2fb73c084a951fb73ea92d651c840
private def data135 : Nat := 0x98c75ad126e34bf452fe18c30bad679d6ae09b374cf158217b3246f589d0aeca4c018d965e273fb81d74052b3fc6e9a62e9c3fb07a851d453fb67ead14920c87c04bd15a9268f3e9d158c04ef37ab262e68af374c0b9d15bf3a9e268d154c07e846dbc19a70f253ca915240fb83e76d3052f678ced4b9a1fb7d3a9e2651c840
private def data137 : Nat := 0xc2975a4168e3dbf15bd0f8c37a2469e86ae39bd04cf157247f3216eb59d0a8ce1c8b25960da73f439d540e872fc6b1a627f13ca4eb850d9a40b67df51392ec870849c1ba325dfe69d5c8403ef67a12b2e16adf78c0b9435bf3a5e269d148c07c840db912ae6f7535a91c840fb73e26dd3e2f675c840b9a1fb67ea32d951c840
private def data140 : Nat := 0x69c1534278edabf152d078c3fba46e98fae69bd04c5173247b32fae169d058ceac851d9624073fb51db406873fc2e9a620973cfbea851d434f7abe251d960c87c84bd15a9263f0e9d1f8c0ae537b4262e6a34f78c0b9d15b0359e264d1f8ca7c840d6519ae2fb73a951c240fb73e86dd3e2f87bc064a951fb76ea93d851c240
private def data145 : Nat := 0x48c159d26ae37bf159d048c37bf26ae26ae37bf048c159d37bf26ae159d048c40c851d962ea73fb51d940c873fb62ea62ea73fb40c8d15973fb62ea51d940c88c049d15ae26bf379d158c04bf37ae26ae26bf378c049d15bf37ae269d158c04c840d951ea62fb73d951c840fb73ea62ea62fb73c84059d1fb73ea62d951c840
private def data148 : Nat := 0x61935d472ce8abf45bd078c3f1a269e2cae69bf0485173d87f321aeb69d045c14c8a2596ed073fb59d740cb23f86e1a62ea13f847bc50d93f0b76ed51a942c87084cd15a92b3fe69d6c8f0ae537b124ae2fb4371c069d85b1359e268d4fac07c840db619ae2f573da915c40fb73e862eb52f873c064d9a1f376ea92d851cb40
private def data154 : Nat := 0x96d15a428ce37bf152fe78c30ba469dc3ae09bd746f158247b8263f159d0aec80c5afd96e42731b31d94068b7fc2e5a62e751cb03a8f4d9a4fb73e251d960c876843c15a92bdf0e9d5c840aef37b1262e1abdf74c069835bf309e268d15ac74e846db519a70c2f35a91c240fb83ed67db02f873c6e459a1fc736a9ed2518b40
private def data158 : Nat := 0x913a5d486ce27bf25fd718c30ba46e9c6ae09bf2475183d47b8263e1f9d0a5c80c5bfa96ed4731231d74058b2fc6e9a6fe913c207a85bd4a42b67ed5139f0c87c849d1ba5263f0e9d5f8c0ae317b4261e6a32f74c0b9d85b2305e469d8fac715846db917ae0c2f3da91c820fb43e567e302f475c861d9abfb7cea63d9528140
private def data159 : Nat := 0xc89a564271e3dbf152d078c3fba469e6fae39bd04c5187247b321fe869d05ace4cf18a962d0735b89d74052b3fc6e1aa21563cb4e78f0d9360b7def51a924c870549c13a82bdfe69d6c8f0ae537b1242ef8b4d71c069a35b13a5e269d4f8c07c840d6917ae25bf35a91c240fb83e76dd3e2fb75c064a981fb76ea38d951c240
private def data160 : Nat := 0x96c354d18ae27bf45bd018c327fa6e923ae79bf046c158d178f26aeb59d043c54ca18d96eb073f271d840cb23fa5e9662e953fa47c8b0d130fb67e251d94ac88c049d15a62b3f7e9d158c04ef376b2aae26bf378c049d15bf37ae269d158c04c840db917ae6f253da91c250fb43e867e652f473c081d9abfb73ea68d952c140
private def data165 : Nat := 0x96875ad12ce34bf45bd018c37fa26e92cae39bf04651d8717f3246eb89d05ac8fca12d960e4735b51d740f823bc6e9a62e9c35b7fa840d1340b67ea51d9f2c876849c13a52bdf0e9d1c8f054e37ba26ae2fbd478c069135b035ae269d1f8c74c840d691ea725bf3da9158c0fb43e762e352fb74c680a91dfb76ea32d951c840
private def data170 : Nat := 0xc6d159487ae32bf1529ed8c3fb0a6748fae07b3246c1d5947b32f6a159d08ece4c8510962da73fb51d042c873fb6e9a6297b3afe048c5d13afb76ed51c92408c674901ba825df3e9d1a8cf54e37b0262e8f34d7bc0691a5b035ae269d1f4c877846d9510ae2fbc3d951c840fb73ea62a302fb7ec684591dfbec6a32d9518740
private def data171 : Nat := 0x68c95a4721e3dbf251d078c3fba469e39ae6dbf04c5187247bf213e869d0a5c1fc8a45960d273ebe4d97068b3fc251a625013fbe7a8c4d9a37bc2ed514960f87c043915ae2bdf869df68c0a1537be248e2abfd74c069135b1354e269d8fac075847d6912ae0fbc3ca915840fb73e26dd0e2fb73c86459a1fb63eac2d9518740
private def data173 : Nat := 0xc9d75a3261e84bf452fe18c30bad67986ae09bd74cf153217b3246f859d0eac5ac0b8f962d473e171e840d5b3fc629a62f913ca07e85bd434db67e251a9f0c8c0745d1ba9263f8e9d158c04ef37ba262e86af374c0b9d15bf3a9e261d854c07e84cdb519a6027f3a951c240fb73e86dd302f67ec841a95bfb673a98de52c140
private def data178 : Nat := 0x62d3594871ecabf45b9018c3fa2d67e8fae67bd04c51392c7132faeb69d058454c018d963ea72fb19d8405b72fc6e3a62e7c3fa40b851d9a3fb76e251d940c87c049d15a82b3fe69d6a8c0fe537b4212e8fb4371c069da5b135ae269d4f8c07e84cd9612a70fb53da915240fb83e76c3052fb78ce64a91dfb76eac3d9512840
private def data179 : Nat := 0x98d153426ce7abf451f098c37bad6e223ae67bd048f15c9c7b62fae159d0834a0c871d96e42f35b71d54068b3fc2e9a62e9b35f70a8c4d134fbace251d960788674cd15a92b3f0e9d5c840aef37b1261e2a3bf74c069d85bf309e268d154ca7e847d2c19a605bf3da915840fb73e26c5b02f673c8e4a91dfc63ea9bd2518740
private def data183 : Nat := 0xc9865da721e34bf452f178c30bad6e9d6ae09b384cf157217b324fe659d08ac8ac0b159de6273f451d74068b3fc2e9a62e9a3cf074851db34fb72ed51a960c8c0745d1ba9268f3e9d158c04ef37ba262e863fa74c0b9d15bf3a9e261d854c07784cd6912ae0fb53a951c840fb73e26de302fb75c6d4a981fb6dea329851c740
private def data184 : Nat := 0x48d7539126ecabf152fe48c30bad67939ae06bd74cf1852c7b621af859d0e34a0c51fd86e42739b81d74092b3fc65ea62e9c35b07a8f4d143fb67ea51d920c87c649d15a82b3f0e9d5a8c04ef37b1262e183bf74c069da5bf30ae269d154c87e84cd9612a705bf3da915240fb83e76c5b02f873c6e4a91df673baced9518240
private def data189 : Nat := 0x9cd75a3261e84bf452fe18c30bad67986ae09bd74cf153217b3246f859d0aec5a0c18d962e473fb71d84052b3fc6e9a62e9c3fb07a851d434fb67ea51d920c8c074bd15a9263f8e9d158c04ef37ab262e86af374c0b9d15bf3a9e261d854c07e840dbc19a62f753ac915240fb73e86dd352f67ec840b9a1fb673a98de51c240
private def data195 : Nat := 0x62395d417cea8bf451de78c3fba2609c9ae0fb38462157d87bf216a059dc43e54c018a96edb73f213d8405b72fc6e9a62e973cf40a851dbaf7b6de2513940c87c04b91da8253fe69df68c05e317ba242e8a34f7bc069d15b135ae269d4f0c87e84cd6912a70fb53da915240fb83e76c3052fb78c6e4d9a1fb67ca3ed9518240
private def data196 : Nat := 0x48c159a26de37bf159d048c37bf26ae26ae37bf048c159d37bf26de159a048c40c851a962ed73fb51d940c873fb62ea62ea73fb40c851d973fb62ed51a940c88c049d15ae26bf379d158c04bf37ae26ae26bf378c049d15bf37ae269d158c04c840d951ea62fb73d951c840fb73ea62ea62fb73c840d951fb73ea62d951c840
private def data197 : Nat := 0x61d753429ce8abf45b9e18c3fa0d6722fae09bd7486153cc78326afb51d049e80c51fd962ba73e419d74068e3fcb25a62eab3c50748f1d934fba7e251d960c87c049d1bae253f869d5f8c0a16374e2bae2634f78c0b9d15b1385e264d9fac07e840db519a62c7f35a91c240fb73e86ddb62f873c0e459a1f37c6a9ed8512b40
private def data203 : Nat := 0x62d95a418ce37bf15bfed8c37a04692c9ae07b3246f158d4783612fb59d0eac54c018d962ea73fb81d9406b73fc52ea62e7a3f540b8c1d93afb7ce251d964087054c91da62b8f3e9d1c845aef37b0262e6abf378c049d15bf382e069d15ac74e845d6910a72fbc3dc915240fb83ea67a302fb78ce46d951fb763aced9512840
private def data206 : Nat := 0x48965ad12ce37bf75bd148c3fa0269e23ae09bf74861d5cc16f273eb59d0a8440c8b1596eda73f2e9d7406823fcb51a6215c3fa07b84ed93afb7de2514960c887043c15a92bdfe69d5c8f04e637a12b1e26abd78c0f9435bf3a9e264d158c075840d6c19ae2fb73ac915240fb73e86ddbe2f873c06459a1f673ea9bd851c240
private def data211 : Nat := 0x628359417ceadbf15fde78c30ba4692c9ae01bd246f358747b326fa859d0e1ce4cf18a962d0735b81d9405b73fc62ea625073cfbea814d93a7b6de25149f0c850649c13a82bdf7e9d1c8405ef37ba262e8abfd74c069135bf37ae269d158c047845d9610ae2cbf3ac915240fb73e86dd302fb7ec68459a1fbe6ca38d9512740
private def data214 : Nat := 0xc2915d3764ea8bf15fde98c30ba267436ae07b482cf159d47b82f6a159d0e3c8fc0b1a964d2735ee9d34058b7fc621a621573cf0ea8b4d9a47b62ed5139f0c870849c15a32bdfe69d5c840bef673a212e6a3df74c019b85b13fae269d854c075846db912ae0c7f3ca915840fb73ed62d302f67ec81459abfbe7ca32d9568140
private def data217 : Nat := 0x68c95da721e34bf45bd718c3fa026e929ae3f0b84c6157d371f246eb59d0a8ce4c8125960da73fb71d540b823fc6e9a6209c3afe7b851d4a3fb67ed5149c2088c740915a62bdf3e9d5a8cf41e37b0261e26bd374c0f98a5bf30ae269d854c175847d6910ae2fbc3ca915840fb73ed62d0e2fb73c864a951fb63eac2d9518740
private def data220 : Nat := 0x69c35da271e84bf452e018c3fbad6798fad79be046c153217b32f64859d0aece0ca18f962d4735b51d840c273fb6e9a627953abe0c8f1d434fb67ed51a920c87c04bd15a9263f8e9d158c0f4e37ab262e86a437bc0f9d15ba3f9e261d854c07c840d6519ae2b7f3a951c240fb73e86dd3e2fb78c64059a1fb67ea93d851c240
private def data221 : Nat := 0xc93a5d4761e82bf452d718c3fb0a69e8f6e09b324ac157d17ba2f6e859d043c51c8b2f960da73e473d940c8e2fb615a62e0135a47c8fbd9a4fb67ed513920c8c6849d1bae253f079da58c0f1347be262e1f34a7bc069d85b0375e269d8f4ca1e84cdb910a6257f3d951c840fb73ea623a02f675c8e4d91bfb76ea32d951c840
private def data226 : Nat := 0xc2d6594871e3abf15b90f8c326ad47e8fae37bd04c51296476321aebf9d058ca0c81df96eb27354e9d5406873fc2b1a6217b3c540a8fed934fb72ea51d960c876049c13a52b8fed9d5c840fe637a12b2e8fabd71c049635b13a5e269d8f4c07c840d9512ae6b7f35a91c840fb73ed62d3e2f67bc84059a1fb76ea32d951c840
private def data231 : Nat := 0x613954a27ce8dbf45bdef8c103a267929ae07bd846f153c87fc2163b59d0ea454cf18d962a073ebe1d8405b73fc629a6279c3af4eb850d1a30b76e251d9f4c87c843915a62bdf0e9d5a8c04ef173b261e26bdf73c049a85bf30ae269d854c17c845d2910ae6b7f3da9154c0fb73e8623062fb7ec841a95dfbe76a38d952c140
private def data232 : Nat := 0x48c159d26ae37bf159d048e37bf26ac26ae37bf048c159d37bf26ac159d048e40c851d962ea73fb51d940c873fb62ea62ea73fb40c851d973fb62ea51d940c88c049d15ae26bf379d158c04bf37ae26ae26bf378c049d15bf37ae269d158c04c840d951ea62fb73d951c840fb73ea62ea62fb73c840d951fb73ea62d951c840
private def data233 : Nat := 0x12d9534876ecabf45b9ef0c321a867d36ae7db804cf159287fc216ab59d0e34e4cfa8d960b2735119d8405273fc6bea625713cb4ea8f0d9a30b67ef51d942c87c84b91da6253f0e9d108ca5ef37b4262e6a34f71c0b9d85bf350e269d84ac17c846db912ae057f3da915240fb73e86c50e2f673c841d9abfb73ca8ed9562140
private def data238 : Nat := 0x19365a427ced8bf54bd078c3f1a269e2fae9db38460157cc76821feb59d0a3485c0bfd962a473e119d74068e3fcb25a62ea13c570b8f4d943fb72ea51d960c87c84591dae2b3f069d158c0f4637ae2bae263b471c0f9d85b03fae269d854c17e849d6510a72cbf3da51c890fb43e7623602f47bc8e159adfb7cea32d9568140
private def data240 : Nat := 0x92ca5d31f6e87b415bf048c37a2d69ed6ae79bf84c015324783216eb59d0afce4c0b8f962da735181d9405273fc6bea625713cae0b8f4d9a3fb67ed514920c87c049d1bae253f869d158c04f637ae2b2e683fa74c0b9d15bf3a5e269d814c07c846db910aef52735a91c240db73e86f30e2f675c814b9adfb7dea382956c140
private def data241 : Nat := 0x38c759d126eb4af45bd018c37af26e929ae36bf84c0175d176f24aeb59d083c54c018d96eba73f271d8405b23fc6e9a62e9c3fa704851db3afb67e251d940c8c6049d15a82b3f7e9d158c04ef37ab268e2abf374c069d15bf37ae269d158c04e846d9c10a72f5b3dc915240fb83ea67a052fb73c6e4d981fb73ea68d951c240
private def data244 : Nat := 0x918754e26ac3dbf25fd098c3eb1a674c6ae3dbf0475128947b3216a8f9d0e5c84c5b2f960da73e131d740c8e2fb659a62e913a547c8f0dbaf0b67ed513924c87c849b13a52edf069d5f8c041367ba2e1e26afd7bc049835b03a5e269d8f4c175840d6917ae2cbf3da91c850fb43e762e362f47bc81059adfb7cea32d9568140
private def data250 : Nat := 0xc9d643a251e87bf452f718c30bad6e986ae09bd74cf153217b325fe869d04ac5ac018d96e4273fb71d84065b3fc2e9a62e9b3cf07a851d434fba7e251d960c8c0745d1ba9263f8e9d158c04ef37ba262e863fa74c0b9d15bf3a9e261d854c07e84cdb519a60f273a951c240fb73e86ddb02f673c8e4a951f367ea98d251cb40
private def data255 : Nat := 0xc69d053a271e84bf1520748c3fbad6e98fae69bd04c5173247b321fe869d0a5c50cab8d962e473f171d84065b3fc2e9a62e913cf70a8b5d434fba7e251d960c80c745d1ba9263f8e9d1f8c04e537ab262e863fa74c0b9d15ba359e261d8f4c07e84cdb519a60f273a951c240fb73e86dd302f678ce4159abfb67ea93d852c140
private def witness (p : Nat) : Nat := (if p < 121 then (if p < 62 then (if p < 33 then (if p < 18 then (if p < 5 then (if p < 1 then data0 else data1) else (if p < 10 then data5 else (if p < 15 then data10 else data15))) else (if p < 25 then (if p < 23 then data18 else data23) else (if p < 27 then data25 else (if p < 28 then data27 else data28)))) else (if p < 44 then (if p < 36 then (if p < 35 then data33 else data35) else (if p < 38 then data36 else (if p < 40 then data38 else data40))) else (if p < 56 then (if p < 48 then data44 else (if p < 54 then data48 else data54)) else (if p < 59 then data56 else (if p < 61 then data59 else data61))))) else (if p < 86 then (if p < 77 then (if p < 70 then (if p < 66 then data62 else data66) else (if p < 72 then data70 else (if p < 74 then data72 else data74))) else (if p < 80 then (if p < 79 then data77 else data79) else (if p < 83 then data80 else (if p < 85 then data83 else data85)))) else (if p < 107 then (if p < 94 then (if p < 88 then data86 else data88) else (if p < 97 then data94 else (if p < 100 then data97 else data100))) else (if p < 114 then (if p < 110 then data107 else (if p < 111 then data110 else data111)) else (if p < 117 then data114 else (if p < 119 then data117 else data119)))))) else (if p < 184 then (if p < 154 then (if p < 135 then (if p < 128 then (if p < 124 then data121 else data124) else (if p < 132 then data128 else (if p < 134 then data132 else data134))) else (if p < 140 then (if p < 137 then data135 else data137) else (if p < 145 then data140 else (if p < 148 then data145 else data148)))) else (if p < 170 then (if p < 159 then (if p < 158 then data154 else data158) else (if p < 160 then data159 else (if p < 165 then data160 else data165))) else (if p < 178 then (if p < 171 then data170 else (if p < 173 then data171 else data173)) else (if p < 179 then data178 else (if p < 183 then data179 else data183))))) else (if p < 221 then (if p < 203 then (if p < 195 then (if p < 189 then data184 else data189) else (if p < 196 then data195 else (if p < 197 then data196 else data197))) else (if p < 214 then (if p < 206 then data203 else (if p < 211 then data206 else data211)) else (if p < 217 then data214 else (if p < 220 then data217 else data220)))) else (if p < 238 then (if p < 231 then (if p < 226 then data221 else data226) else (if p < 232 then data231 else (if p < 233 then data232 else data233))) else (if p < 244 then (if p < 240 then data238 else (if p < 241 then data240 else data241)) else (if p < 250 then data244 else (if p < 255 then data250 else data255)))))))
private def freeDigits : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, used => !used.testBit x && freeDigits xs (used ||| 2^x)
private theorem freeDigits_sound (xs : List Nat) (used : Nat) (ok : freeDigits xs used = true) :
    xs.Nodup ∧ ∀ x ∈ xs, used.testBit x = false := by
  induction xs generalizing used with
  | nil => simp
  | cons a xs ih =>
    change ((!used.testBit a) && freeDigits xs (used ||| 2^a)) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ha, tail⟩ := ok
    obtain ⟨nodup, fresh⟩ := ih _ tail
    have clear : used.testBit a = false := by simpa using ha
    refine ⟨List.nodup_cons.mpr ⟨?_, nodup⟩, ?_⟩
    · intro mem
      have h := fresh a mem
      simp [Nat.testBit_or] at h
    · intro x mem
      rcases List.mem_cons.mp mem with e | e
      · simpa [e] using clear
      · have h := fresh x e
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h
        exact h.1
private def okWord (p word : Nat) : Bool :=
  let other := readDigit word
  ((List.range 48).all fun h => freeDigits ((List.range 16).map (fun j => other (place h j))) 0) &&
    (decide (other p ≠ grid p) && clues.all (fun q => decide (q = p ∨ other q = grid q)))
private def ok (p : Nat) := okWord p (witness p)
private theorem board0 : okWord 0 data0 = true := by decide +kernel
private theorem clue0 : ok 0 = true := by simp only [ok, show witness 0 = data0 from rfl, board0]
private theorem board1 : okWord 1 data1 = true := by decide +kernel
private theorem clue1 : ok 1 = true := by simp only [ok, show witness 1 = data1 from rfl, board1]
private theorem board5 : okWord 5 data5 = true := by decide +kernel
private theorem clue5 : ok 5 = true := by simp only [ok, show witness 5 = data5 from rfl, board5]
private theorem board10 : okWord 10 data10 = true := by decide +kernel
private theorem clue10 : ok 10 = true := by simp only [ok, show witness 10 = data10 from rfl, board10]
private theorem board15 : okWord 15 data15 = true := by decide +kernel
private theorem clue15 : ok 15 = true := by simp only [ok, show witness 15 = data15 from rfl, board15]
private theorem board18 : okWord 18 data18 = true := by decide +kernel
private theorem clue18 : ok 18 = true := by simp only [ok, show witness 18 = data18 from rfl, board18]
private theorem board23 : okWord 23 data23 = true := by decide +kernel
private theorem clue23 : ok 23 = true := by simp only [ok, show witness 23 = data23 from rfl, board23]
private theorem board25 : okWord 25 data25 = true := by decide +kernel
private theorem clue25 : ok 25 = true := by simp only [ok, show witness 25 = data25 from rfl, board25]
private theorem board27 : okWord 27 data27 = true := by decide +kernel
private theorem clue27 : ok 27 = true := by simp only [ok, show witness 27 = data27 from rfl, board27]
private theorem board28 : okWord 28 data28 = true := by decide +kernel
private theorem clue28 : ok 28 = true := by simp only [ok, show witness 28 = data28 from rfl, board28]
private theorem board33 : okWord 33 data33 = true := by decide +kernel
private theorem clue33 : ok 33 = true := by simp only [ok, show witness 33 = data33 from rfl, board33]
private theorem board35 : okWord 35 data35 = true := by decide +kernel
private theorem clue35 : ok 35 = true := by simp only [ok, show witness 35 = data35 from rfl, board35]
private theorem board36 : okWord 36 data36 = true := by decide +kernel
private theorem clue36 : ok 36 = true := by simp only [ok, show witness 36 = data36 from rfl, board36]
private theorem board38 : okWord 38 data38 = true := by decide +kernel
private theorem clue38 : ok 38 = true := by simp only [ok, show witness 38 = data38 from rfl, board38]
private theorem board40 : okWord 40 data40 = true := by decide +kernel
private theorem clue40 : ok 40 = true := by simp only [ok, show witness 40 = data40 from rfl, board40]
private theorem board44 : okWord 44 data44 = true := by decide +kernel
private theorem clue44 : ok 44 = true := by simp only [ok, show witness 44 = data44 from rfl, board44]
private theorem board48 : okWord 48 data48 = true := by decide +kernel
private theorem clue48 : ok 48 = true := by simp only [ok, show witness 48 = data48 from rfl, board48]
private theorem board54 : okWord 54 data54 = true := by decide +kernel
private theorem clue54 : ok 54 = true := by simp only [ok, show witness 54 = data54 from rfl, board54]
private theorem board56 : okWord 56 data56 = true := by decide +kernel
private theorem clue56 : ok 56 = true := by simp only [ok, show witness 56 = data56 from rfl, board56]
private theorem board59 : okWord 59 data59 = true := by decide +kernel
private theorem clue59 : ok 59 = true := by simp only [ok, show witness 59 = data59 from rfl, board59]
private theorem board61 : okWord 61 data61 = true := by decide +kernel
private theorem clue61 : ok 61 = true := by simp only [ok, show witness 61 = data61 from rfl, board61]
private theorem board62 : okWord 62 data62 = true := by decide +kernel
private theorem clue62 : ok 62 = true := by simp only [ok, show witness 62 = data62 from rfl, board62]
private theorem board66 : okWord 66 data66 = true := by decide +kernel
private theorem clue66 : ok 66 = true := by simp only [ok, show witness 66 = data66 from rfl, board66]
private theorem board70 : okWord 70 data70 = true := by decide +kernel
private theorem clue70 : ok 70 = true := by simp only [ok, show witness 70 = data70 from rfl, board70]
private theorem board72 : okWord 72 data72 = true := by decide +kernel
private theorem clue72 : ok 72 = true := by simp only [ok, show witness 72 = data72 from rfl, board72]
private theorem board74 : okWord 74 data74 = true := by decide +kernel
private theorem clue74 : ok 74 = true := by simp only [ok, show witness 74 = data74 from rfl, board74]
private theorem board77 : okWord 77 data77 = true := by decide +kernel
private theorem clue77 : ok 77 = true := by simp only [ok, show witness 77 = data77 from rfl, board77]
private theorem board79 : okWord 79 data79 = true := by decide +kernel
private theorem clue79 : ok 79 = true := by simp only [ok, show witness 79 = data79 from rfl, board79]
private theorem board80 : okWord 80 data80 = true := by decide +kernel
private theorem clue80 : ok 80 = true := by simp only [ok, show witness 80 = data80 from rfl, board80]
private theorem board83 : okWord 83 data83 = true := by decide +kernel
private theorem clue83 : ok 83 = true := by simp only [ok, show witness 83 = data83 from rfl, board83]
private theorem board85 : okWord 85 data85 = true := by decide +kernel
private theorem clue85 : ok 85 = true := by simp only [ok, show witness 85 = data85 from rfl, board85]
private theorem board86 : okWord 86 data86 = true := by decide +kernel
private theorem clue86 : ok 86 = true := by simp only [ok, show witness 86 = data86 from rfl, board86]
private theorem board88 : okWord 88 data88 = true := by decide +kernel
private theorem clue88 : ok 88 = true := by simp only [ok, show witness 88 = data88 from rfl, board88]
private theorem board94 : okWord 94 data94 = true := by decide +kernel
private theorem clue94 : ok 94 = true := by simp only [ok, show witness 94 = data94 from rfl, board94]
private theorem board97 : okWord 97 data97 = true := by decide +kernel
private theorem clue97 : ok 97 = true := by simp only [ok, show witness 97 = data97 from rfl, board97]
private theorem board100 : okWord 100 data100 = true := by decide +kernel
private theorem clue100 : ok 100 = true := by simp only [ok, show witness 100 = data100 from rfl, board100]
private theorem board107 : okWord 107 data107 = true := by decide +kernel
private theorem clue107 : ok 107 = true := by simp only [ok, show witness 107 = data107 from rfl, board107]
private theorem board110 : okWord 110 data110 = true := by decide +kernel
private theorem clue110 : ok 110 = true := by simp only [ok, show witness 110 = data110 from rfl, board110]
private theorem board111 : okWord 111 data111 = true := by decide +kernel
private theorem clue111 : ok 111 = true := by simp only [ok, show witness 111 = data111 from rfl, board111]
private theorem board114 : okWord 114 data114 = true := by decide +kernel
private theorem clue114 : ok 114 = true := by simp only [ok, show witness 114 = data114 from rfl, board114]
private theorem board117 : okWord 117 data117 = true := by decide +kernel
private theorem clue117 : ok 117 = true := by simp only [ok, show witness 117 = data117 from rfl, board117]
private theorem board119 : okWord 119 data119 = true := by decide +kernel
private theorem clue119 : ok 119 = true := by simp only [ok, show witness 119 = data119 from rfl, board119]
private theorem board121 : okWord 121 data121 = true := by decide +kernel
private theorem clue121 : ok 121 = true := by simp only [ok, show witness 121 = data121 from rfl, board121]
private theorem board124 : okWord 124 data124 = true := by decide +kernel
private theorem clue124 : ok 124 = true := by simp only [ok, show witness 124 = data124 from rfl, board124]
private theorem board128 : okWord 128 data128 = true := by decide +kernel
private theorem clue128 : ok 128 = true := by simp only [ok, show witness 128 = data128 from rfl, board128]
private theorem board132 : okWord 132 data132 = true := by decide +kernel
private theorem clue132 : ok 132 = true := by simp only [ok, show witness 132 = data132 from rfl, board132]
private theorem board134 : okWord 134 data134 = true := by decide +kernel
private theorem clue134 : ok 134 = true := by simp only [ok, show witness 134 = data134 from rfl, board134]
private theorem board135 : okWord 135 data135 = true := by decide +kernel
private theorem clue135 : ok 135 = true := by simp only [ok, show witness 135 = data135 from rfl, board135]
private theorem board137 : okWord 137 data137 = true := by decide +kernel
private theorem clue137 : ok 137 = true := by simp only [ok, show witness 137 = data137 from rfl, board137]
private theorem board140 : okWord 140 data140 = true := by decide +kernel
private theorem clue140 : ok 140 = true := by simp only [ok, show witness 140 = data140 from rfl, board140]
private theorem board145 : okWord 145 data145 = true := by decide +kernel
private theorem clue145 : ok 145 = true := by simp only [ok, show witness 145 = data145 from rfl, board145]
private theorem board148 : okWord 148 data148 = true := by decide +kernel
private theorem clue148 : ok 148 = true := by simp only [ok, show witness 148 = data148 from rfl, board148]
private theorem board154 : okWord 154 data154 = true := by decide +kernel
private theorem clue154 : ok 154 = true := by simp only [ok, show witness 154 = data154 from rfl, board154]
private theorem board158 : okWord 158 data158 = true := by decide +kernel
private theorem clue158 : ok 158 = true := by simp only [ok, show witness 158 = data158 from rfl, board158]
private theorem board159 : okWord 159 data159 = true := by decide +kernel
private theorem clue159 : ok 159 = true := by simp only [ok, show witness 159 = data159 from rfl, board159]
private theorem board160 : okWord 160 data160 = true := by decide +kernel
private theorem clue160 : ok 160 = true := by simp only [ok, show witness 160 = data160 from rfl, board160]
private theorem board165 : okWord 165 data165 = true := by decide +kernel
private theorem clue165 : ok 165 = true := by simp only [ok, show witness 165 = data165 from rfl, board165]
private theorem board170 : okWord 170 data170 = true := by decide +kernel
private theorem clue170 : ok 170 = true := by simp only [ok, show witness 170 = data170 from rfl, board170]
private theorem board171 : okWord 171 data171 = true := by decide +kernel
private theorem clue171 : ok 171 = true := by simp only [ok, show witness 171 = data171 from rfl, board171]
private theorem board173 : okWord 173 data173 = true := by decide +kernel
private theorem clue173 : ok 173 = true := by simp only [ok, show witness 173 = data173 from rfl, board173]
private theorem board178 : okWord 178 data178 = true := by decide +kernel
private theorem clue178 : ok 178 = true := by simp only [ok, show witness 178 = data178 from rfl, board178]
private theorem board179 : okWord 179 data179 = true := by decide +kernel
private theorem clue179 : ok 179 = true := by simp only [ok, show witness 179 = data179 from rfl, board179]
private theorem board183 : okWord 183 data183 = true := by decide +kernel
private theorem clue183 : ok 183 = true := by simp only [ok, show witness 183 = data183 from rfl, board183]
private theorem board184 : okWord 184 data184 = true := by decide +kernel
private theorem clue184 : ok 184 = true := by simp only [ok, show witness 184 = data184 from rfl, board184]
private theorem board189 : okWord 189 data189 = true := by decide +kernel
private theorem clue189 : ok 189 = true := by simp only [ok, show witness 189 = data189 from rfl, board189]
private theorem board195 : okWord 195 data195 = true := by decide +kernel
private theorem clue195 : ok 195 = true := by simp only [ok, show witness 195 = data195 from rfl, board195]
private theorem board196 : okWord 196 data196 = true := by decide +kernel
private theorem clue196 : ok 196 = true := by simp only [ok, show witness 196 = data196 from rfl, board196]
private theorem board197 : okWord 197 data197 = true := by decide +kernel
private theorem clue197 : ok 197 = true := by simp only [ok, show witness 197 = data197 from rfl, board197]
private theorem board203 : okWord 203 data203 = true := by decide +kernel
private theorem clue203 : ok 203 = true := by simp only [ok, show witness 203 = data203 from rfl, board203]
private theorem board206 : okWord 206 data206 = true := by decide +kernel
private theorem clue206 : ok 206 = true := by simp only [ok, show witness 206 = data206 from rfl, board206]
private theorem board211 : okWord 211 data211 = true := by decide +kernel
private theorem clue211 : ok 211 = true := by simp only [ok, show witness 211 = data211 from rfl, board211]
private theorem board214 : okWord 214 data214 = true := by decide +kernel
private theorem clue214 : ok 214 = true := by simp only [ok, show witness 214 = data214 from rfl, board214]
private theorem board217 : okWord 217 data217 = true := by decide +kernel
private theorem clue217 : ok 217 = true := by simp only [ok, show witness 217 = data217 from rfl, board217]
private theorem board220 : okWord 220 data220 = true := by decide +kernel
private theorem clue220 : ok 220 = true := by simp only [ok, show witness 220 = data220 from rfl, board220]
private theorem board221 : okWord 221 data221 = true := by decide +kernel
private theorem clue221 : ok 221 = true := by simp only [ok, show witness 221 = data221 from rfl, board221]
private theorem board226 : okWord 226 data226 = true := by decide +kernel
private theorem clue226 : ok 226 = true := by simp only [ok, show witness 226 = data226 from rfl, board226]
private theorem board231 : okWord 231 data231 = true := by decide +kernel
private theorem clue231 : ok 231 = true := by simp only [ok, show witness 231 = data231 from rfl, board231]
private theorem board232 : okWord 232 data232 = true := by decide +kernel
private theorem clue232 : ok 232 = true := by simp only [ok, show witness 232 = data232 from rfl, board232]
private theorem board233 : okWord 233 data233 = true := by decide +kernel
private theorem clue233 : ok 233 = true := by simp only [ok, show witness 233 = data233 from rfl, board233]
private theorem board238 : okWord 238 data238 = true := by decide +kernel
private theorem clue238 : ok 238 = true := by simp only [ok, show witness 238 = data238 from rfl, board238]
private theorem board240 : okWord 240 data240 = true := by decide +kernel
private theorem clue240 : ok 240 = true := by simp only [ok, show witness 240 = data240 from rfl, board240]
private theorem board241 : okWord 241 data241 = true := by decide +kernel
private theorem clue241 : ok 241 = true := by simp only [ok, show witness 241 = data241 from rfl, board241]
private theorem board244 : okWord 244 data244 = true := by decide +kernel
private theorem clue244 : ok 244 = true := by simp only [ok, show witness 244 = data244 from rfl, board244]
private theorem board250 : okWord 250 data250 = true := by decide +kernel
private theorem clue250 : ok 250 = true := by simp only [ok, show witness 250 = data250 from rfl, board250]
private theorem board255 : okWord 255 data255 = true := by decide +kernel
private theorem clue255 : ok 255 = true := by simp only [ok, show witness 255 = data255 from rfl, board255]
private theorem checked : clues.all ok = true := by
  simp only [clues, List.all_cons, List.all_nil, Bool.true_and, clue0, clue1, clue5, clue10, clue15, clue18, clue23, clue25, clue27, clue28, clue33, clue35, clue36, clue38, clue40, clue44, clue48, clue54, clue56, clue59, clue61, clue62, clue66, clue70, clue72, clue74, clue77, clue79, clue80, clue83, clue85, clue86, clue88, clue94, clue97, clue100, clue107, clue110, clue111, clue114, clue117, clue119, clue121, clue124, clue128, clue132, clue134, clue135, clue137, clue140, clue145, clue148, clue154, clue158, clue159, clue160, clue165, clue170, clue171, clue173, clue178, clue179, clue183, clue184, clue189, clue195, clue196, clue197, clue203, clue206, clue211, clue214, clue217, clue220, clue221, clue226, clue231, clue232, clue233, clue238, clue240, clue241, clue244, clue250, clue255]
theorem _root_.solution :
    let clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
    let place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    clues.toFinset.card = 85 ∧ ∀ p ∈ clues, ∃ other : Nat → Nat,
      (∀ j, other j < 16) ∧
      (∀ h < 48, ((List.range 16).map (fun j => other (place h j))).Nodup) ∧
      other p ≠ grid p ∧ ∀ q ∈ clues, q ≠ p → other q = grid q := by
  change clues.toFinset.card = 85 ∧ _
  refine ⟨by decide +kernel, ?_⟩
  intro p hp
  have proof := List.all_eq_true.mp checked p hp
  change (_ && (_ && _)) = true at proof
  simp only [Bool.and_eq_true] at proof
  obtain ⟨houses, diff, agreement⟩ := proof
  refine ⟨readDigit (witness p), fun j => Nat.mod_lt _ (by decide : 0 < 16), ?_, of_decide_eq_true diff, ?_⟩
  · intro h bound
    exact (freeDigits_sound _ _ (List.all_eq_true.mp houses h (List.mem_range.mpr bound))).1
  · intro q hq neq
    exact (of_decide_eq_true (List.all_eq_true.mp agreement q hq)).resolve_left neq
end XORClues85
#print axioms solution
